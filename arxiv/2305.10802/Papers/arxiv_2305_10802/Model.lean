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

public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Binary RET6 Polytropic Gas Mixture Model and Global Variables

Formalizes Section 2 (equations of state, interaction and relaxation production terms,
positive-definite stability matrix, global mixture quantities and identities, and non-equilibrium
average temperature $\mathcal{T}$) of Ruggeri–Taniguchi (`arXiv:2305.10802v1`).

## Main declarations

- `speciesPressure`, `speciesInternalEnergy`, `speciesPressure_pos`,
  `mul_speciesInternalEnergy_eq`: thermal and caloric equations of state for polytropic constituent
  $\alpha \in \{1, 2\}$.
- `prodLambda`, `prodEta`, `prodZeta`, `prodMomentum`, `prodEnergy`, `prodMomFlux`,
  `stabilityMatrix`, `stabilityMatrix_posDef_iff`, `prodEnergy_momFlux_zero_iff`,
  `prodInterchange_zero_iff`: production terms and positive-definite phenomenological matrix from
  `\eqref{eq:production_interaction}`–`\eqref{eq:stability_matrix}`.
- `globalDensity`, `globalVelocity`, `globalPressure`, `intrinsicEnergy`, `globalEnergy`,
  `globalShearStress`, `globalDynPressure`, `globalHeatFlux`, `globalExtraFlux`,
  `avgTemperature`: global mixture variables and algebraic identities `diffusion_momentum_balance`,
  `diffusionVel_two_eq`, `globalShearStress_eq`, `globalDynPressure_eq`, `avgTemperature_spec`,
  `avgTemperature_pos`, `avgTemperature_eq_of_eq`.

## Source correspondence

- `arXiv_shock_binary_ET6.tex` (`arXiv:2305.10802v1`):
  - Section 2 (`\label{sec:Model}`, `\eqref{eq:production_interaction}`, `\eqref{eq:main_field}`,
    `\eqref{eq:stability_matrix}`): `speciesPressure`, `speciesInternalEnergy`, `prodLambda`,
    `prodEta`, `prodZeta`, `prodMomentum`, `prodEnergy`, `prodMomFlux`, `stabilityMatrix`,
    `stabilityMatrix_posDef_iff`.
  - Section 2.1 (global mixture definitions and average temperature): `globalDensity` through
    `avgTemperature`, `globalShearStress_eq`, `globalDynPressure_eq`, `avgTemperature_spec`.

## Formalization Notes

None in this module (see `Papers/arxiv_2305_10802/Equilibrium.lean` and
`README.md#formalization-notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2305_10802

section EquationsOfState

/-- Thermal equation of state $p_\alpha = \frac{k_B}{m_\alpha} \rho_\alpha T_\alpha$ for a
polytropic ideal gas constituent. -/
def speciesPressure (kB m ρ T : ℝ) : ℝ :=
  kB / m * ρ * T

/-- Defining equation of `speciesPressure`. -/
theorem speciesPressure_def (kB m ρ T : ℝ) :
    speciesPressure kB m ρ T = kB / m * ρ * T := by rfl

/-- Positivity of `speciesPressure` under positive parameters. -/
theorem speciesPressure_pos {kB m ρ T : ℝ}
    (hkB : 0 < kB) (hm : 0 < m) (hρ : 0 < ρ) (hT : 0 < T) :
    0 < speciesPressure kB m ρ T := by
  rw [speciesPressure_def]
  positivity

/-- Caloric equation of state
$\varepsilon_\alpha = \frac{k_B}{m_\alpha (\gamma_\alpha - 1)} T_\alpha$ for a polytropic ideal
gas constituent. -/
def speciesInternalEnergy (kB m γ T : ℝ) : ℝ :=
  kB / (m * (γ - 1)) * T

/-- Defining equation of `speciesInternalEnergy`. -/
theorem speciesInternalEnergy_def (kB m γ T : ℝ) :
    speciesInternalEnergy kB m γ T = kB / (m * (γ - 1)) * T := by rfl

/-- Density times specific internal energy equals $\frac{p_\alpha}{\gamma_\alpha - 1}$ when
$m_\alpha \ne 0$ and $\gamma_\alpha \ne 1$. -/
theorem mul_speciesInternalEnergy_eq {kB m γ ρ T : ℝ} (hm : m ≠ 0) (hγ : γ ≠ 1) :
    ρ * speciesInternalEnergy kB m γ T = speciesPressure kB m ρ T / (γ - 1) := by
  rw [speciesInternalEnergy_def, speciesPressure_def]
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ
  field_simp [hm, hγ1]

end EquationsOfState

section ProductionTerms

/-- Non-equilibrium main-field difference $\hat{\Lambda}_1$ governing momentum interchange:
$\hat{\Lambda}_1 = -\frac{u_1}{T_1}(1 - \frac{\Pi_1}{p_1}) +
\frac{u_2}{T_2}(1 - \frac{\Pi_2}{p_2})$. -/
def prodLambda (u₁ u₂ T₁ T₂ p₁ p₂ dynP₁ dynP₂ : ℝ) : ℝ :=
  -(u₁ / T₁) * (1 - dynP₁ / p₁) + u₂ / T₂ * (1 - dynP₂ / p₂)

/-- Defining equation of `prodLambda`. -/
theorem prodLambda_def (u₁ u₂ T₁ T₂ p₁ p₂ dynP₁ dynP₂ : ℝ) :
    prodLambda u₁ u₂ T₁ T₂ p₁ p₂ dynP₁ dynP₂ =
      -(u₁ / T₁) * (1 - dynP₁ / p₁) + u₂ / T₂ * (1 - dynP₂ / p₂) := by rfl

/-- Non-equilibrium main-field difference $\hat{\eta}_1$ governing thermal interchange:
$\hat{\eta}_1 = \frac{1}{2 T_1}(1 - \frac{\Pi_1}{p_1}) - \frac{1}{2 T_2}(1 - \frac{\Pi_2}{p_2})$.
-/
def prodEta (T₁ T₂ p₁ p₂ dynP₁ dynP₂ : ℝ) : ℝ :=
  1 / (2 * T₁) * (1 - dynP₁ / p₁) - 1 / (2 * T₂) * (1 - dynP₂ / p₂)

/-- Defining equation of `prodEta`. -/
theorem prodEta_def (T₁ T₂ p₁ p₂ dynP₁ dynP₂ : ℝ) :
    prodEta T₁ T₂ p₁ p₂ dynP₁ dynP₂ =
      1 / (2 * T₁) * (1 - dynP₁ / p₁) - 1 / (2 * T₂) * (1 - dynP₂ / p₂) := by rfl

/-- Non-equilibrium main-field difference $\hat{\zeta}_1$ governing dynamic-pressure interchange:
$\hat{\zeta}_1 = -\frac{1}{(5 - 3\gamma_1) T_1} \frac{\Pi_1}{p_1} +
\frac{1}{(5 - 3\gamma_2) T_2} \frac{\Pi_2}{p_2}$. -/
def prodZeta (γ₁ γ₂ T₁ T₂ p₁ p₂ dynP₁ dynP₂ : ℝ) : ℝ :=
  -(1 / ((5 - 3 * γ₁) * T₁)) * (dynP₁ / p₁) + 1 / ((5 - 3 * γ₂) * T₂) * (dynP₂ / p₂)

/-- Defining equation of `prodZeta`. -/
theorem prodZeta_def (γ₁ γ₂ T₁ T₂ p₁ p₂ dynP₁ dynP₂ : ℝ) :
    prodZeta γ₁ γ₂ T₁ T₂ p₁ p₂ dynP₁ dynP₂ =
      -(1 / ((5 - 3 * γ₁) * T₁)) * (dynP₁ / p₁) +
        1 / ((5 - 3 * γ₂) * T₂) * (dynP₂ / p₂) := by rfl

/-- Momentum interchange production $\hat{m}_1 = \psi_{11} \hat{\Lambda}_1$. -/
def prodMomentum (ψ₁₁ Λ₁ : ℝ) : ℝ :=
  ψ₁₁ * Λ₁

/-- Defining equation of `prodMomentum`. -/
theorem prodMomentum_def (ψ₁₁ Λ₁ : ℝ) : prodMomentum ψ₁₁ Λ₁ = ψ₁₁ * Λ₁ := by rfl

/-- Energy interchange production $\hat{e}_1 = 2 (\theta_{11} \hat{\eta}_1 + \kappa_{11}
\hat{\zeta}_1)$. -/
def prodEnergy (θ₁₁ κ₁₁ η₁ ζ₁ : ℝ) : ℝ :=
  2 * (θ₁₁ * η₁ + κ₁₁ * ζ₁)

/-- Defining equation of `prodEnergy`. -/
theorem prodEnergy_def (θ₁₁ κ₁₁ η₁ ζ₁ : ℝ) :
    prodEnergy θ₁₁ κ₁₁ η₁ ζ₁ = 2 * (θ₁₁ * η₁ + κ₁₁ * ζ₁) := by rfl

/-- Momentum-flux interchange production $\hat{\omega}_1 = 2 (\kappa_{11} \hat{\eta}_1 + \phi_{11}
\hat{\zeta}_1)$. -/
def prodMomFlux (κ₁₁ φ₁₁ η₁ ζ₁ : ℝ) : ℝ :=
  2 * (κ₁₁ * η₁ + φ₁₁ * ζ₁)

/-- Defining equation of `prodMomFlux`. -/
theorem prodMomFlux_def (κ₁₁ φ₁₁ η₁ ζ₁ : ℝ) :
    prodMomFlux κ₁₁ φ₁₁ η₁ ζ₁ = 2 * (κ₁₁ * η₁ + φ₁₁ * ζ₁) := by rfl

/-- Phenomenological $2 \times 2$ symmetric matrix
$\begin{pmatrix} \theta_{11} & \kappa_{11} \\ \kappa_{11} & \phi_{11} \end{pmatrix}$
from the entropy-production quadratic form. -/
def stabilityMatrix (θ₁₁ κ₁₁ φ₁₁ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => θ₁₁
    | 0, 1 => κ₁₁
    | 1, 0 => κ₁₁
    | 1, 1 => φ₁₁

/-- Entry-wise characterization of `stabilityMatrix`. -/
@[simp, grind =]
theorem stabilityMatrix_apply (θ₁₁ κ₁₁ φ₁₁ : ℝ) (i j : Fin 2) :
    stabilityMatrix θ₁₁ κ₁₁ φ₁₁ i j = match i, j with
      | 0, 0 => θ₁₁
      | 0, 1 => κ₁₁
      | 1, 0 => κ₁₁
      | 1, 1 => φ₁₁ := by rfl

/-- The $2 \times 2$ matrix `stabilityMatrix` is positive definite if and only if
$\theta_{11} > 0$ and $\theta_{11} \phi_{11} - \kappa_{11}^2 > 0$. -/
theorem stabilityMatrix_posDef_iff (θ₁₁ κ₁₁ φ₁₁ : ℝ) :
    (stabilityMatrix θ₁₁ κ₁₁ φ₁₁).PosDef ↔ 0 < θ₁₁ ∧ 0 < θ₁₁ * φ₁₁ - κ₁₁ ^ 2 := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  constructor
  · rintro ⟨_, hpos⟩
    have h0 : ![(1 : ℝ), 0] ≠ 0 := by
      intro h
      have := congrFun h 0
      norm_num at this
    have hθ : 0 < θ₁₁ := by
      have hq := hpos h0
      simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, stabilityMatrix_apply] at hq
      linarith
    have h1 : ![(-κ₁₁ : ℝ), θ₁₁] ≠ 0 := by
      intro h
      have := congrFun h 1
      norm_num at this
      linarith
    have hdet : 0 < θ₁₁ * φ₁₁ - κ₁₁ ^ 2 := by
      have hq := hpos h1
      simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, stabilityMatrix_apply] at hq
      have hfac : -κ₁₁ * (θ₁₁ * -κ₁₁ + κ₁₁ * θ₁₁) + θ₁₁ * (κ₁₁ * -κ₁₁ + φ₁₁ * θ₁₁) =
          θ₁₁ * (θ₁₁ * φ₁₁ - κ₁₁ ^ 2) := by ring
      rw [hfac] at hq
      nlinarith
    exact ⟨hθ, hdet⟩
  · rintro ⟨hθ, hdet⟩
    refine ⟨?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp
    · intro x hx
      have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
        by_contra h
        push Not at h
        apply hx
        ext i
        fin_cases i <;> simp [h.1, h.2]
      have hsq : θ₁₁ * (x 0 * (θ₁₁ * x 0 + κ₁₁ * x 1) + x 1 * (κ₁₁ * x 0 + φ₁₁ * x 1)) =
          (θ₁₁ * x 0 + κ₁₁ * x 1) ^ 2 + (θ₁₁ * φ₁₁ - κ₁₁ ^ 2) * x 1 ^ 2 := by ring
      have hpos_prod : 0 < θ₁₁ * (x 0 * (θ₁₁ * x 0 + κ₁₁ * x 1) +
          x 1 * (κ₁₁ * x 0 + φ₁₁ * x 1)) := by
        rw [hsq]
        rcases hne with hx0 | hx1
        · by_cases hx1' : x 1 = 0
          · have hz : θ₁₁ * x 0 + κ₁₁ * x 1 = θ₁₁ * x 0 := by rw [hx1', mul_zero, add_zero]
            have h1 : 0 < (θ₁₁ * x 0 + κ₁₁ * x 1) ^ 2 := by
              rw [hz]
              exact sq_pos_of_ne_zero (mul_ne_zero hθ.ne' hx0)
            have h2 : 0 ≤ (θ₁₁ * φ₁₁ - κ₁₁ ^ 2) * x 1 ^ 2 := by rw [hx1']; norm_num
            linarith
          · have h2 : 0 < (θ₁₁ * φ₁₁ - κ₁₁ ^ 2) * x 1 ^ 2 :=
              mul_pos hdet (sq_pos_of_ne_zero hx1')
            have h1 : 0 ≤ (θ₁₁ * x 0 + κ₁₁ * x 1) ^ 2 := sq_nonneg _
            linarith
        · have h2 : 0 < (θ₁₁ * φ₁₁ - κ₁₁ ^ 2) * x 1 ^ 2 := mul_pos hdet (sq_pos_of_ne_zero hx1)
          have h1 : 0 ≤ (θ₁₁ * x 0 + κ₁₁ * x 1) ^ 2 := sq_nonneg _
          linarith
      have hmain : 0 < x 0 * (θ₁₁ * x 0 + κ₁₁ * x 1) + x 1 * (κ₁₁ * x 0 + φ₁₁ * x 1) :=
        (mul_pos_iff_of_pos_left hθ).mp hpos_prod
      simpa [dotProduct, Matrix.mulVec, Fin.sum_univ_two] using hmain

/-- Under `stabilityMatrix_posDef_iff`, the quadratic-form vectors vanish iff
$\hat{\eta}_1 = \hat{\zeta}_1 = 0$. -/
theorem prodEnergy_momFlux_zero_iff {θ₁₁ κ₁₁ φ₁₁ η₁ ζ₁ : ℝ}
    (hpos : (stabilityMatrix θ₁₁ κ₁₁ φ₁₁).PosDef) :
    prodEnergy θ₁₁ κ₁₁ η₁ ζ₁ = 0 ∧ prodMomFlux κ₁₁ φ₁₁ η₁ ζ₁ = 0 ↔ η₁ = 0 ∧ ζ₁ = 0 := by
  rw [stabilityMatrix_posDef_iff] at hpos
  rw [prodEnergy_def, prodMomFlux_def]
  constructor
  · rintro ⟨hE, hW⟩
    have hE' : θ₁₁ * η₁ + κ₁₁ * ζ₁ = 0 := by linarith
    have hW' : κ₁₁ * η₁ + φ₁₁ * ζ₁ = 0 := by linarith
    have hcomb : (θ₁₁ * φ₁₁ - κ₁₁ ^ 2) * ζ₁ = 0 := by
      calc (θ₁₁ * φ₁₁ - κ₁₁ ^ 2) * ζ₁
          = θ₁₁ * (κ₁₁ * η₁ + φ₁₁ * ζ₁) - κ₁₁ * (θ₁₁ * η₁ + κ₁₁ * ζ₁) := by ring
        _ = 0 := by rw [hW', hE']; ring
    have hζ : ζ₁ = 0 := (mul_eq_zero.mp hcomb).resolve_left hpos.2.ne'
    rw [hζ, mul_zero, add_zero] at hE'
    have hη : η₁ = 0 := (mul_eq_zero.mp hE').resolve_left hpos.1.ne'
    exact ⟨hη, hζ⟩
  · rintro ⟨rfl, rfl⟩
    simp

/-- Vanishing of $\hat{m}_1$, $\hat{e}_1$, and $\hat{\omega}_1$ under $\psi_{11} > 0$ and positive
definiteness of `stabilityMatrix` is equivalent to $\hat{\Lambda}_1 = \hat{\eta}_1 =
\hat{\zeta}_1 = 0$. -/
theorem prodInterchange_zero_iff {ψ₁₁ θ₁₁ κ₁₁ φ₁₁ Λ₁ η₁ ζ₁ : ℝ}
    (hψ : 0 < ψ₁₁) (hpos : (stabilityMatrix θ₁₁ κ₁₁ φ₁₁).PosDef) :
    prodMomentum ψ₁₁ Λ₁ = 0 ∧ prodEnergy θ₁₁ κ₁₁ η₁ ζ₁ = 0 ∧
      prodMomFlux κ₁₁ φ₁₁ η₁ ζ₁ = 0 ↔ Λ₁ = 0 ∧ η₁ = 0 ∧ ζ₁ = 0 := by
  rw [prodMomentum_def]
  constructor
  · rintro ⟨hm, hE, hW⟩
    have hΛ : Λ₁ = 0 := (mul_eq_zero.mp hm).resolve_left hψ.ne'
    have hηζ := (prodEnergy_momFlux_zero_iff hpos).mp ⟨hE, hW⟩
    exact ⟨hΛ, hηζ.1, hηζ.2⟩
  · rintro ⟨rfl, rfl, rfl⟩
    refine ⟨mul_zero ψ₁₁, ?_⟩
    exact (prodEnergy_momFlux_zero_iff hpos).mpr ⟨rfl, rfl⟩

end ProductionTerms

section GlobalQuantities

/-- Global mixture mass density $\rho = \rho_1 + \rho_2$. -/
def globalDensity (ρ₁ ρ₂ : ℝ) : ℝ :=
  ρ₁ + ρ₂

/-- Defining equation of `globalDensity`. -/
theorem globalDensity_def (ρ₁ ρ₂ : ℝ) : globalDensity ρ₁ ρ₂ = ρ₁ + ρ₂ := by rfl

/-- Mixture center-of-mass velocity $v = \frac{\rho_1 v_1 + \rho_2 v_2}{\rho_1 + \rho_2}$. -/
def globalVelocity (ρ₁ v₁ ρ₂ v₂ : ℝ) : ℝ :=
  (ρ₁ * v₁ + ρ₂ * v₂) / (ρ₁ + ρ₂)

/-- Defining equation of `globalVelocity`. -/
theorem globalVelocity_def (ρ₁ v₁ ρ₂ v₂ : ℝ) :
    globalVelocity ρ₁ v₁ ρ₂ v₂ = (ρ₁ * v₁ + ρ₂ * v₂) / (ρ₁ + ρ₂) := by rfl

/-- Total mixture pressure $p = p_1 + p_2$. -/
def globalPressure (p₁ p₂ : ℝ) : ℝ :=
  p₁ + p₂

/-- Defining equation of `globalPressure`. -/
theorem globalPressure_def (p₁ p₂ : ℝ) : globalPressure p₁ p₂ = p₁ + p₂ := by rfl

/-- Intrinsic part of the global specific internal energy
$\varepsilon_{\mathrm{int}} = \frac{\rho_1 \varepsilon_1 + \rho_2 \varepsilon_2}{\rho_1 + \rho_2}$.
-/
def intrinsicEnergy (ρ₁ ε₁ ρ₂ ε₂ : ℝ) : ℝ :=
  (ρ₁ * ε₁ + ρ₂ * ε₂) / (ρ₁ + ρ₂)

/-- Defining equation of `intrinsicEnergy`. -/
theorem intrinsicEnergy_def (ρ₁ ε₁ ρ₂ ε₂ : ℝ) :
    intrinsicEnergy ρ₁ ε₁ ρ₂ ε₂ = (ρ₁ * ε₁ + ρ₂ * ε₂) / (ρ₁ + ρ₂) := by rfl

/-- Global specific internal energy $\varepsilon$ satisfying
$\rho \varepsilon = \rho \varepsilon_{\mathrm{int}} + \frac{1}{2} \sum_\alpha \rho_\alpha
u_\alpha^2$. -/
def globalEnergy (ρ₁ ε₁ u₁ ρ₂ ε₂ u₂ : ℝ) : ℝ :=
  (ρ₁ * ε₁ + ρ₂ * ε₂ + (1 / 2 : ℝ) * (ρ₁ * u₁ ^ 2 + ρ₂ * u₂ ^ 2)) / (ρ₁ + ρ₂)

/-- Defining equation of `globalEnergy`. -/
theorem globalEnergy_def (ρ₁ ε₁ u₁ ρ₂ ε₂ u₂ : ℝ) :
    globalEnergy ρ₁ ε₁ u₁ ρ₂ ε₂ u₂ =
      (ρ₁ * ε₁ + ρ₂ * ε₂ + (1 / 2 : ℝ) * (ρ₁ * u₁ ^ 2 + ρ₂ * u₂ ^ 2)) / (ρ₁ + ρ₂) := by rfl

/-- Global shear stress induced by diffusion:
$\sigma = -\frac{2}{3} (\rho_1 u_1^2 + \rho_2 u_2^2)$. -/
def globalShearStress (ρ₁ u₁ ρ₂ u₂ : ℝ) : ℝ :=
  -(2 / 3 : ℝ) * (ρ₁ * u₁ ^ 2 + ρ₂ * u₂ ^ 2)

/-- Defining equation of `globalShearStress`. -/
theorem globalShearStress_def (ρ₁ u₁ ρ₂ u₂ : ℝ) :
    globalShearStress ρ₁ u₁ ρ₂ u₂ = -(2 / 3 : ℝ) * (ρ₁ * u₁ ^ 2 + ρ₂ * u₂ ^ 2) := by rfl

/-- Global dynamic pressure
$\Pi = (\Pi_1 + \frac{1}{3} \rho_1 u_1^2) + (\Pi_2 + \frac{1}{3} \rho_2 u_2^2)$. -/
def globalDynPressure (ρ₁ dynP₁ u₁ ρ₂ dynP₂ u₂ : ℝ) : ℝ :=
  (dynP₁ + (1 / 3 : ℝ) * ρ₁ * u₁ ^ 2) + (dynP₂ + (1 / 3 : ℝ) * ρ₂ * u₂ ^ 2)

/-- Defining equation of `globalDynPressure`. -/
theorem globalDynPressure_def (ρ₁ dynP₁ u₁ ρ₂ dynP₂ u₂ : ℝ) :
    globalDynPressure ρ₁ dynP₁ u₁ ρ₂ dynP₂ u₂ =
      (dynP₁ + (1 / 3 : ℝ) * ρ₁ * u₁ ^ 2) + (dynP₂ + (1 / 3 : ℝ) * ρ₂ * u₂ ^ 2) := by rfl

/-- Global heat flux
$q = \sum_\alpha (\frac{1}{2} \rho_\alpha u_\alpha^2 + \rho_\alpha \varepsilon_\alpha +
p_\alpha + \Pi_\alpha) u_\alpha$. -/
def globalHeatFlux (ρ₁ ε₁ p₁ dynP₁ u₁ ρ₂ ε₂ p₂ dynP₂ u₂ : ℝ) : ℝ :=
  ((1 / 2 : ℝ) * ρ₁ * u₁ ^ 2 + ρ₁ * ε₁ + p₁ + dynP₁) * u₁ +
    ((1 / 2 : ℝ) * ρ₂ * u₂ ^ 2 + ρ₂ * ε₂ + p₂ + dynP₂) * u₂

/-- Defining equation of `globalHeatFlux`. -/
theorem globalHeatFlux_def (ρ₁ ε₁ p₁ dynP₁ u₁ ρ₂ ε₂ p₂ dynP₂ u₂ : ℝ) :
    globalHeatFlux ρ₁ ε₁ p₁ dynP₁ u₁ ρ₂ ε₂ p₂ dynP₂ u₂ =
      ((1 / 2 : ℝ) * ρ₁ * u₁ ^ 2 + ρ₁ * ε₁ + p₁ + dynP₁) * u₁ +
        ((1 / 2 : ℝ) * ρ₂ * u₂ ^ 2 + ρ₂ * ε₂ + p₂ + dynP₂) * u₂ := by rfl

/-- Global extra flux
$Q = \sum_\alpha (\frac{1}{2} \rho_\alpha u_\alpha^2 + \frac{5}{2} (p_\alpha + \Pi_\alpha))
u_\alpha$. -/
def globalExtraFlux (p₁ dynP₁ ρ₁ u₁ p₂ dynP₂ ρ₂ u₂ : ℝ) : ℝ :=
  ((1 / 2 : ℝ) * ρ₁ * u₁ ^ 2 + (5 / 2 : ℝ) * (p₁ + dynP₁)) * u₁ +
    ((1 / 2 : ℝ) * ρ₂ * u₂ ^ 2 + (5 / 2 : ℝ) * (p₂ + dynP₂)) * u₂

/-- Defining equation of `globalExtraFlux`. -/
theorem globalExtraFlux_def (p₁ dynP₁ ρ₁ u₁ p₂ dynP₂ ρ₂ u₂ : ℝ) :
    globalExtraFlux p₁ dynP₁ ρ₁ u₁ p₂ dynP₂ ρ₂ u₂ =
      ((1 / 2 : ℝ) * ρ₁ * u₁ ^ 2 + (5 / 2 : ℝ) * (p₁ + dynP₁)) * u₁ +
        ((1 / 2 : ℝ) * ρ₂ * u₂ ^ 2 + (5 / 2 : ℝ) * (p₂ + dynP₂)) * u₂ := by rfl

/-- Conservation of total momentum with respect to diffusion velocities:
$\rho_1 u_1 + \rho_2 u_2 = 0$ where $u_\alpha = v_\alpha - v$. -/
theorem diffusion_momentum_balance {ρ₁ v₁ ρ₂ v₂ : ℝ} (hρ : ρ₁ + ρ₂ ≠ 0) :
    let v := globalVelocity ρ₁ v₁ ρ₂ v₂
    ρ₁ * (v₁ - v) + ρ₂ * (v₂ - v) = 0 := by
  dsimp only
  rw [globalVelocity_def]
  field_simp [hρ]
  ring

/-- Relation between the two diffusion velocities: $u_2 = -\frac{\rho_1}{\rho_2} u_1$. -/
theorem diffusionVel_two_eq {ρ₁ v₁ ρ₂ v₂ : ℝ} (hρ : ρ₁ + ρ₂ ≠ 0) (hρ₂ : ρ₂ ≠ 0) :
    let v := globalVelocity ρ₁ v₁ ρ₂ v₂
    v₂ - v = -(ρ₁ / ρ₂) * (v₁ - v) := by
  dsimp only
  have hbal := diffusion_momentum_balance (ρ₁ := ρ₁) (v₁ := v₁) (ρ₂ := ρ₂) (v₂ := v₂) hρ
  field_simp [hρ₂]
  linarith

/-- Global shear stress identity:
$\sigma = -\frac{2}{3} \frac{\rho_1 \rho}{\rho_2} u_1^2$. -/
theorem globalShearStress_eq {ρ₁ v₁ ρ₂ v₂ : ℝ} (hρ : ρ₁ + ρ₂ ≠ 0) (hρ₂ : ρ₂ ≠ 0) :
    let v := globalVelocity ρ₁ v₁ ρ₂ v₂
    globalShearStress ρ₁ (v₁ - v) ρ₂ (v₂ - v) =
      -(2 / 3 : ℝ) * (ρ₁ * globalDensity ρ₁ ρ₂ / ρ₂) * (v₁ - v) ^ 2 := by
  dsimp only
  rw [globalShearStress_def, globalDensity_def,
    diffusionVel_two_eq (ρ₁ := ρ₁) (v₁ := v₁) (ρ₂ := ρ₂) (v₂ := v₂) hρ hρ₂]
  field_simp [hρ₂]
  ring

/-- Global dynamic pressure identity: $\Pi = \Pi_1 + \Pi_2 - \frac{\sigma}{2}$. -/
theorem globalDynPressure_eq (ρ₁ dynP₁ u₁ ρ₂ dynP₂ u₂ : ℝ) :
    globalDynPressure ρ₁ dynP₁ u₁ ρ₂ dynP₂ u₂ =
      dynP₁ + dynP₂ - globalShearStress ρ₁ u₁ ρ₂ u₂ / 2 := by
  rw [globalDynPressure_def, globalShearStress_def]
  ring

/-- Non-equilibrium average temperature $\mathcal{T}$ defined so that the intrinsic internal energy
matches a single-temperature mixture:
$\rho_1 \varepsilon_1(\mathcal{T}) + \rho_2 \varepsilon_2(\mathcal{T}) =
\rho_1 \varepsilon_1(T_1) + \rho_2 \varepsilon_2(T_2)$. -/
def avgTemperature (m₁ γ₁ ρ₁ T₁ m₂ γ₂ ρ₂ T₂ : ℝ) : ℝ :=
  (ρ₁ / (m₁ * (γ₁ - 1)) * T₁ + ρ₂ / (m₂ * (γ₂ - 1)) * T₂) /
    (ρ₁ / (m₁ * (γ₁ - 1)) + ρ₂ / (m₂ * (γ₂ - 1)))

/-- Defining equation of `avgTemperature`. -/
theorem avgTemperature_def (m₁ γ₁ ρ₁ T₁ m₂ γ₂ ρ₂ T₂ : ℝ) :
    avgTemperature m₁ γ₁ ρ₁ T₁ m₂ γ₂ ρ₂ T₂ =
      (ρ₁ / (m₁ * (γ₁ - 1)) * T₁ + ρ₂ / (m₂ * (γ₂ - 1)) * T₂) /
        (ρ₁ / (m₁ * (γ₁ - 1)) + ρ₂ / (m₂ * (γ₂ - 1))) := by rfl

/-- Characterization and uniqueness of the non-equilibrium average temperature $\mathcal{T}$. -/
theorem avgTemperature_spec {kB m₁ γ₁ ρ₁ T₁ m₂ γ₂ ρ₂ T₂ T : ℝ}
    (hkB : kB ≠ 0) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hγ₁ : 1 < γ₁) (hγ₂ : 1 < γ₂)
    (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) :
    ρ₁ * speciesInternalEnergy kB m₁ γ₁ T + ρ₂ * speciesInternalEnergy kB m₂ γ₂ T =
        ρ₁ * speciesInternalEnergy kB m₁ γ₁ T₁ + ρ₂ * speciesInternalEnergy kB m₂ γ₂ T₂ ↔
      T = avgTemperature m₁ γ₁ ρ₁ T₁ m₂ γ₂ ρ₂ T₂ := by
  rw [avgTemperature_def, speciesInternalEnergy_def, speciesInternalEnergy_def,
    speciesInternalEnergy_def, speciesInternalEnergy_def]
  have hw₁ : 0 < ρ₁ / (m₁ * (γ₁ - 1)) := by
    have : 0 < γ₁ - 1 := sub_pos.mpr hγ₁
    positivity
  have hw₂ : 0 < ρ₂ / (m₂ * (γ₂ - 1)) := by
    have : 0 < γ₂ - 1 := sub_pos.mpr hγ₂
    positivity
  have hsum : ρ₁ / (m₁ * (γ₁ - 1)) + ρ₂ / (m₂ * (γ₂ - 1)) ≠ 0 := (add_pos hw₁ hw₂).ne'
  have hm₁' : m₁ ≠ 0 := hm₁.ne'
  have hm₂' : m₂ ≠ 0 := hm₂.ne'
  have hγ₁' : γ₁ - 1 ≠ 0 := (sub_pos.mpr hγ₁).ne'
  have hγ₂' : γ₂ - 1 ≠ 0 := (sub_pos.mpr hγ₂).ne'
  constructor
  · intro h
    have hscaled :
        (ρ₁ / (m₁ * (γ₁ - 1)) + ρ₂ / (m₂ * (γ₂ - 1))) * T =
          ρ₁ / (m₁ * (γ₁ - 1)) * T₁ + ρ₂ / (m₂ * (γ₂ - 1)) * T₂ := by
      have hk : kB * ((ρ₁ / (m₁ * (γ₁ - 1)) + ρ₂ / (m₂ * (γ₂ - 1))) * T) =
          kB * (ρ₁ / (m₁ * (γ₁ - 1)) * T₁ + ρ₂ / (m₂ * (γ₂ - 1)) * T₂) := by
        calc kB * ((ρ₁ / (m₁ * (γ₁ - 1)) + ρ₂ / (m₂ * (γ₂ - 1))) * T)
            = ρ₁ * (kB / (m₁ * (γ₁ - 1)) * T) + ρ₂ * (kB / (m₂ * (γ₂ - 1)) * T) := by
              field_simp [hm₁', hm₂', hγ₁', hγ₂']
          _ = ρ₁ * (kB / (m₁ * (γ₁ - 1)) * T₁) + ρ₂ * (kB / (m₂ * (γ₂ - 1)) * T₂) := h
          _ = kB * (ρ₁ / (m₁ * (γ₁ - 1)) * T₁ + ρ₂ / (m₂ * (γ₂ - 1)) * T₂) := by
              field_simp [hm₁', hm₂', hγ₁', hγ₂']
      exact mul_left_cancel₀ hkB hk
    exact eq_div_of_mul_eq hsum (by linarith)
  · intro hT
    rw [hT]
    field_simp [hm₁', hm₂', hγ₁', hγ₂', hsum]

/-- Positivity of `avgTemperature` when constituent temperatures and densities are positive. -/
theorem avgTemperature_pos {m₁ γ₁ ρ₁ T₁ m₂ γ₂ ρ₂ T₂ : ℝ}
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hγ₁ : 1 < γ₁) (hγ₂ : 1 < γ₂)
    (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) (hT₁ : 0 < T₁) (hT₂ : 0 < T₂) :
    0 < avgTemperature m₁ γ₁ ρ₁ T₁ m₂ γ₂ ρ₂ T₂ := by
  rw [avgTemperature_def]
  have : 0 < γ₁ - 1 := sub_pos.mpr hγ₁
  have : 0 < γ₂ - 1 := sub_pos.mpr hγ₂
  positivity

/-- When both species share the same temperature $T$, the average temperature equals $T$. -/
theorem avgTemperature_eq_of_eq {m₁ γ₁ ρ₁ m₂ γ₂ ρ₂ T : ℝ}
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hγ₁ : 1 < γ₁) (hγ₂ : 1 < γ₂)
    (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) :
    avgTemperature m₁ γ₁ ρ₁ T m₂ γ₂ ρ₂ T = T := by
  rw [avgTemperature_def]
  have hw₁ : 0 < ρ₁ / (m₁ * (γ₁ - 1)) := by
    have : 0 < γ₁ - 1 := sub_pos.mpr hγ₁
    positivity
  have hw₂ : 0 < ρ₂ / (m₂ * (γ₂ - 1)) := by
    have : 0 < γ₂ - 1 := sub_pos.mpr hγ₂
    positivity
  have hsum : ρ₁ / (m₁ * (γ₁ - 1)) + ρ₂ / (m₂ * (γ₂ - 1)) ≠ 0 := (add_pos hw₁ hw₂).ne'
  field_simp [hsum]

end GlobalQuantities

end Papers.arxiv_2305_10802
