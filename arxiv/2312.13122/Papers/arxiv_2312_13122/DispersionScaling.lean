module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Govind S. Krishnaswami, T. R. Vishnu,
   "Screwon spectral statistics and dispersion relation in the quantum Rajeev-Ranken model",
   arXiv:2312.13122 (v1), https://arxiv.org/abs/2312.13122, DOI:
   https://doi.org/10.1016/j.physd.2024.134170. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2312_13122.FiniteDifference
public import Papers.arxiv_2312_13122.Model

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Strong-Coupling Dimensionless Scaling and $(\lambda k)^{2/3}$ Dispersion Law

Formalizes Section 6 (`s:dispersion-relation-screwon`, Eqs. 50–53, lines 733–795) of Krishnaswami
and Vishnu (`arXiv:2312.13122v1`), proved unconditionally under standard Lean axioms:
1. Dimensionless parameters $\tilde{\sigma} = \lambda k m^3 / \hbar$, $\tilde{p}_z = m p_z / \hbar$,
   strong-coupling remainder $\delta_{\mathrm{sc}} = 4 \mu / (m^2 \lambda^2)$, and the affine
   energy rescaling $E = p_z^2 / (2\mu) + k^2 m^2 / 2 + (\hbar^2 / (\mu m^2)) \tilde{\varepsilon}$
   (Eqs. 50–53).
2. Exact rescaling equivalence between the $a = 0$ radial Schrödinger equation (`radialOpGen` at
   $a = 0$) in dimensional radius $r = m \tilde{r}$ and the dimensionless radial operator
   `dimlessRadialOp`, together with its strong-coupling limit (`deltaSc = 0`, Eqs. 51–52) and
   intermediate-wavenumber limit (`deltaSc = 0` and $-4 \tilde{p}_z / \tilde{\sigma} = 0$, Eq. 53)
   and exact remainder identities.
3. Exact rescaling $\tilde{r} = \tilde{\sigma}^{-1/3} s$ of the pure quartic radial operator,
   reducing the eigenvalue problem to unit coupling and yielding the $\tilde{\varepsilon} \propto
   \tilde{\sigma}^{2/3} \propto (\lambda k)^{2/3}$ dispersion scaling law for highly excited
   states (lines 760–762).

## Main declarations
- `dimlessSigma`, `dimlessPz`, `strongCouplingRemainder`, `dimlessEnergy`, `energyFromDimless`,
  `energyFromDimless_dimlessEnergy`, `dimlessEnergy_energyFromDimless`: dimensionless parameters
  and affine energy transformation.
- `dimlessRadialOp`, `radialOpGen_zero_rescaled_iff`, `strongCouplingLimitOp`,
  `intermediateWavenumberLimitOp`: dimensionless radial differential operator, rescaling
  equivalence, and asymptotic limit operators with exact remainder identities.
- `pureQuarticRadialOp`, `pureQuartic_two_thirds_scaling`, `pureQuartic_two_thirds_dispersion`:
  pure quartic radial operator and $(\lambda k)^{2/3}$ scaling law.

## Source correspondence
- `Screwon-Spectrum.tex` (`s:dispersion-relation-screwon`,
  lines 733–795, Eqs. 50–53).

## Formalization notes
- None in Section 6.
-/

namespace Papers.arxiv_2312_13122

public noncomputable section

/-- Dimensionless coupling-wavenumber parameter `σ̃ = λ k m³ / ħ` (Eq. 52). -/
def dimlessSigma (hbar m k lam : ℝ) : ℝ :=
  lam * k * m ^ 3 / hbar

/-- Dimensionless axial momentum `p̃_z = m p_z / ħ` (Eq. 52). -/
def dimlessPz (hbar m pz : ℝ) : ℝ :=
  m * pz / hbar

/-- Dimensionless strong-coupling remainder `δ_sc = 4 μ / (m² λ²)` controlling the `k² / 2` term
in the quadratic potential coefficient `α` (Eq. 50). -/
def strongCouplingRemainder (mu m lam : ℝ) : ℝ :=
  4 * mu / (m ^ 2 * lam ^ 2)

/-- Dimensionless shifted energy `ε̃ = (μ m² / ħ²) (E - p_z² / (2 μ) - k² m² / 2)` (Eq. 52). -/
def dimlessEnergy (hbar mu k m pz E : ℝ) : ℝ :=
  (mu * m ^ 2 / hbar ^ 2) * (E - pz ^ 2 / (2 * mu) - k ^ 2 * m ^ 2 / 2)

/-- Dimensional energy `E = p_z² / (2 μ) + k² m² / 2 + (ħ² / (μ m²)) ε̃` reconstructed from the
dimensionless shifted eigenvalue `ε̃` (Eq. 52). -/
def energyFromDimless (hbar mu k m pz eps : ℝ) : ℝ :=
  pz ^ 2 / (2 * mu) + k ^ 2 * m ^ 2 / 2 + (hbar ^ 2 / (mu * m ^ 2)) * eps

/-- Recovering dimensional energy `E` from `dimlessEnergy` (Eq. 52). -/
theorem energyFromDimless_dimlessEnergy {hbar mu m : ℝ}
    (hhbar : hbar ≠ 0) (hmu : mu ≠ 0) (hm : m ≠ 0) (k pz E : ℝ) :
    energyFromDimless hbar mu k m pz (dimlessEnergy hbar mu k m pz E) = E := by
  simp only [energyFromDimless, dimlessEnergy]
  field_simp [hhbar, hmu, hm]
  ring

/-- Recovering dimensionless shifted energy `ε̃` from `energyFromDimless` (Eq. 52). -/
theorem dimlessEnergy_energyFromDimless {hbar mu m : ℝ}
    (hhbar : hbar ≠ 0) (hmu : mu ≠ 0) (hm : m ≠ 0) (k pz eps : ℝ) :
    dimlessEnergy hbar mu k m pz (energyFromDimless hbar mu k m pz eps) = eps := by
  simp only [dimlessEnergy, energyFromDimless]
  field_simp [hhbar, hmu, hm]
  ring

/-- `dimlessSigma` is nonzero whenever `ħ`, `m`, `k`, and `λ` are nonzero. -/
theorem dimlessSigma_ne_zero {hbar m k lam : ℝ}
    (hhbar : hbar ≠ 0) (hm : m ≠ 0) (hk : k ≠ 0) (hlam : lam ≠ 0) :
    dimlessSigma hbar m k lam ≠ 0 := by
  simp only [dimlessSigma]
  positivity

/-- `dimlessSigma` is strictly positive when `ħ, m, k, λ > 0`. -/
theorem dimlessSigma_pos {hbar m k lam : ℝ}
    (hhbar : 0 < hbar) (hm : 0 < m) (hk : 0 < k) (hlam : 0 < lam) :
    0 < dimlessSigma hbar m k lam := by
  simp only [dimlessSigma]
  positivity

/-- `dimlessSigma` depends on `(λ, k)` solely through the product `λ * k`. -/
theorem dimlessSigma_eq_of_mul_eq {hbar m k₁ lam₁ k₂ lam₂ : ℝ} (h : lam₁ * k₁ = lam₂ * k₂) :
    dimlessSigma hbar m k₁ lam₁ = dimlessSigma hbar m k₂ lam₂ := by
  simp only [dimlessSigma, h]

/-- Under the strong-coupling condition `λ > 2 √μ / m` (Eq. 50), the strong-coupling remainder
satisfies `0 < δ_sc < 1`. -/
theorem strongCouplingRemainder_lt_one {mu m lam : ℝ}
    (hmu : 0 < mu) (hm : 0 < m) (hlam : 2 * Real.sqrt mu / m < lam) :
    strongCouplingRemainder mu m lam < 1 := by
  have hsqrt : 0 < Real.sqrt mu := Real.sqrt_pos.mpr hmu
  have hmlam : 2 * Real.sqrt mu < m * lam := by
    linarith [(div_lt_iff₀ hm).mp hlam]
  have hsq : (2 * Real.sqrt mu) ^ 2 < (m * lam) ^ 2 := by nlinarith
  have h4mu : 4 * mu < m ^ 2 * lam ^ 2 := by
    have hsq' : (2 * Real.sqrt mu) ^ 2 = 4 * mu := by
      calc
        (2 * Real.sqrt mu) ^ 2 = 4 * (Real.sqrt mu) ^ 2 := by ring
        _ = 4 * mu := by rw [Real.sq_sqrt hmu.le]
    nlinarith
  have hden : 0 < m ^ 2 * lam ^ 2 := by linarith
  simp only [strongCouplingRemainder]
  exact (div_lt_one hden).mpr h4mu

/-- Under the lower intermediate-wavenumber bound `4 p_z / (m² λ) < k` with `p_z > 0` (Eq. 53),
the dimensionless ratio `4 p̃_z / σ̃` is strictly less than `1`. -/
theorem four_pz_div_sigma_lt_one {hbar m k lam pz : ℝ}
    (hhbar : 0 < hbar) (hm : 0 < m) (hlam : 0 < lam) (hpz : 0 < pz)
    (hk : 4 * pz / (m ^ 2 * lam) < k) :
    4 * dimlessPz hbar m pz / dimlessSigma hbar m k lam < 1 := by
  have hlow_pos : 0 < 4 * pz / (m ^ 2 * lam) := by positivity
  have hk_pos : 0 < k := by linarith
  have hratio : 4 * dimlessPz hbar m pz / dimlessSigma hbar m k lam =
      4 * pz / (k * (m ^ 2 * lam)) := by
    simp only [dimlessPz, dimlessSigma]
    field_simp [hhbar.ne', hm.ne', hlam.ne', hk_pos.ne']
  rw [hratio, div_lt_one (by positivity)]
  exact (div_lt_iff₀ (by positivity)).mp hk

/-- Dimensionless radial differential operator in the rescaled coordinate `r̃ = r / m` (Eq. 51
including the exact strong-coupling remainder `δ_sc = 4 μ / (m² λ²)`). -/
def dimlessRadialOp (sigmaTilde pzTilde deltaSc : ℝ) (l : ℤ)
    (rTilde rhoTilde rhoTilde' rhoTilde'' : ℝ) : ℝ :=
  -(1 / 2 : ℝ) * (rhoTilde'' + (1 / rTilde) * rhoTilde' - ((l : ℝ) ^ 2 / rTilde ^ 2) * rhoTilde) +
    ((sigmaTilde ^ 2 / 8) * ((1 - 4 * pzTilde / sigmaTilde + deltaSc) * rTilde ^ 2 + rTilde ^ 4) +
      (l : ℝ) * sigmaTilde / 2) * rhoTilde

private lemma radialPotential_eq (mu k m lam pz r : ℝ) :
    radialPotential mu k m lam pz r =
      (lam ^ 2 * k ^ 2 * m ^ 2 / (8 * mu) - lam * k * pz / (2 * mu) + k ^ 2 / 2) * r ^ 2 +
        (lam ^ 2 * k ^ 2 / (8 * mu)) * r ^ 4 := by
  rw [radialPotential_def, alphaCoeff_def, betaCoeff_def]

/-- Exact operator rescaling identity relating `radialOpGen` at `a = 0` in dimensional radius
`r = m * r̃` to `dimlessRadialOp` (Eqs. 51–52). -/
theorem radialOpGen_zero_rescaled_eq {hbar mu k m lam rTilde : ℝ}
    (hhbar : hbar ≠ 0) (hmu : mu ≠ 0) (hm : m ≠ 0) (hk : k ≠ 0) (hlam : lam ≠ 0)
    (hrTilde : rTilde ≠ 0) (pz : ℝ) (l : ℤ) (rhoTilde rhoTilde' rhoTilde'' : ℝ) :
    radialOpGen hbar mu k m lam pz 0 l (m * rTilde) rhoTilde
        (m⁻¹ * rhoTilde') (m ^ (-2 : ℤ) * rhoTilde'') -
      (pz ^ 2 / (2 * mu) + k ^ 2 * m ^ 2 / 2) * rhoTilde =
    (hbar ^ 2 / (mu * m ^ 2)) *
      dimlessRadialOp (dimlessSigma hbar m k lam) (dimlessPz hbar m pz)
        (strongCouplingRemainder mu m lam) l rTilde rhoTilde rhoTilde' rhoTilde'' := by
  rw [radialOpGen_def, radialPotential_eq]
  simp only [dimlessRadialOp, dimlessSigma, dimlessPz, strongCouplingRemainder,
    zpow_neg, zpow_two]
  field_simp [hhbar, hmu, hm, hk, hlam, hrTilde]
  ring

/-- **Exact dimensionless radial rescaling equivalence** (Eqs. 50–52): for `m > 0`, `ħ ≠ 0`,
`μ ≠ 0`, `λ ≠ 0`, `k ≠ 0`, and `r̃ > 0`, the dimensional `a = 0` radial eigenvalue equation at
`r = m r̃` is equivalent to the dimensionless radial eigenvalue equation with eigenvalue
`dimlessEnergy ħ μ k m p_z E`. -/
theorem radialOpGen_zero_rescaled_iff {hbar mu k m lam pz E rTilde : ℝ}
    (hm : 0 < m) (hhbar : hbar ≠ 0) (hmu : mu ≠ 0) (hlam : lam ≠ 0) (hk : k ≠ 0)
    (hrTilde : 0 < rTilde) (l : ℤ) (rhoTilde rhoTilde' rhoTilde'' : ℝ) :
    radialOpGen hbar mu k m lam pz 0 l (m * rTilde) rhoTilde
        (m⁻¹ * rhoTilde') (m ^ (-2 : ℤ) * rhoTilde'') = E * rhoTilde ↔
      dimlessRadialOp (dimlessSigma hbar m k lam) (dimlessPz hbar m pz)
        (strongCouplingRemainder mu m lam) l rTilde rhoTilde rhoTilde' rhoTilde'' =
      dimlessEnergy hbar mu k m pz E * rhoTilde := by
  have hm_ne : m ≠ 0 := hm.ne'
  have hr_ne : rTilde ≠ 0 := hrTilde.ne'
  have hscale_ne : hbar ^ 2 / (mu * m ^ 2) ≠ 0 := by positivity
  have hop := radialOpGen_zero_rescaled_eq hhbar hmu hm_ne hk hlam hr_ne pz l
    rhoTilde rhoTilde' rhoTilde''
  have hrhs : E * rhoTilde - (pz ^ 2 / (2 * mu) + k ^ 2 * m ^ 2 / 2) * rhoTilde =
      (hbar ^ 2 / (mu * m ^ 2)) * (dimlessEnergy hbar mu k m pz E * rhoTilde) := by
    simp only [dimlessEnergy]
    field_simp [hhbar, hmu, hm_ne]
    ring
  calc
    radialOpGen hbar mu k m lam pz 0 l (m * rTilde) rhoTilde
        (m⁻¹ * rhoTilde') (m ^ (-2 : ℤ) * rhoTilde'') = E * rhoTilde
      ↔ radialOpGen hbar mu k m lam pz 0 l (m * rTilde) rhoTilde
          (m⁻¹ * rhoTilde') (m ^ (-2 : ℤ) * rhoTilde'') -
        (pz ^ 2 / (2 * mu) + k ^ 2 * m ^ 2 / 2) * rhoTilde =
        E * rhoTilde - (pz ^ 2 / (2 * mu) + k ^ 2 * m ^ 2 / 2) * rhoTilde := by
          constructor
          · intro h; rw [h]
          · intro h; linarith
    _ ↔ (hbar ^ 2 / (mu * m ^ 2)) *
          dimlessRadialOp (dimlessSigma hbar m k lam) (dimlessPz hbar m pz)
            (strongCouplingRemainder mu m lam) l rTilde rhoTilde rhoTilde' rhoTilde'' =
        (hbar ^ 2 / (mu * m ^ 2)) * (dimlessEnergy hbar mu k m pz E * rhoTilde) := by
          rw [hop, hrhs]
    _ ↔ dimlessRadialOp (dimlessSigma hbar m k lam) (dimlessPz hbar m pz)
          (strongCouplingRemainder mu m lam) l rTilde rhoTilde rhoTilde' rhoTilde'' =
        dimlessEnergy hbar mu k m pz E * rhoTilde :=
          mul_right_inj' hscale_ne

/-- Strong-coupling limit of the dimensionless radial operator (`deltaSc = 0`, Eqs. 51–52),
depending on `(λ, k)` solely through `σ̃ = λ k m³ / ħ`. -/
def strongCouplingLimitOp (sigmaTilde pzTilde : ℝ) (l : ℤ)
    (rTilde rhoTilde rhoTilde' rhoTilde'' : ℝ) : ℝ :=
  dimlessRadialOp sigmaTilde pzTilde 0 l rTilde rhoTilde rhoTilde' rhoTilde''

/-- Intermediate-wavenumber strong-coupling limit of the dimensionless radial operator
(`deltaSc = 0` and `-4 * pzTilde / sigmaTilde = 0`, Eq. 53), depending solely on `σ̃`. -/
def intermediateWavenumberLimitOp (sigmaTilde : ℝ) (l : ℤ)
    (rTilde rhoTilde rhoTilde' rhoTilde'' : ℝ) : ℝ :=
  dimlessRadialOp sigmaTilde 0 0 l rTilde rhoTilde rhoTilde' rhoTilde''

/-- Exact difference between `dimlessRadialOp` and its strong-coupling limit `deltaSc = 0`. -/
theorem dimlessRadialOp_sub_strongCouplingLimitOp (sigmaTilde pzTilde deltaSc : ℝ) (l : ℤ)
    (rTilde rhoTilde rhoTilde' rhoTilde'' : ℝ) :
    dimlessRadialOp sigmaTilde pzTilde deltaSc l rTilde rhoTilde rhoTilde' rhoTilde'' -
      strongCouplingLimitOp sigmaTilde pzTilde l rTilde rhoTilde rhoTilde' rhoTilde'' =
    (sigmaTilde ^ 2 / 8) * deltaSc * rTilde ^ 2 * rhoTilde := by
  simp only [dimlessRadialOp, strongCouplingLimitOp]
  ring

/-- Physical parameter form of the strong-coupling remainder `(μ k² m⁴ / (2 ħ²)) r̃² ρ̃`. -/
theorem dimlessRadialOp_sub_strongCouplingLimitOp_phys {hbar mu m lam : ℝ}
    (hhbar : hbar ≠ 0) (hm : m ≠ 0) (hlam : lam ≠ 0) (k pz : ℝ) (l : ℤ)
    (rTilde rhoTilde rhoTilde' rhoTilde'' : ℝ) :
    dimlessRadialOp (dimlessSigma hbar m k lam) (dimlessPz hbar m pz)
        (strongCouplingRemainder mu m lam) l rTilde rhoTilde rhoTilde' rhoTilde'' -
      strongCouplingLimitOp (dimlessSigma hbar m k lam) (dimlessPz hbar m pz) l
        rTilde rhoTilde rhoTilde' rhoTilde'' =
    (mu * k ^ 2 * m ^ 4 / (2 * hbar ^ 2)) * rTilde ^ 2 * rhoTilde := by
  rw [dimlessRadialOp_sub_strongCouplingLimitOp]
  simp only [dimlessSigma, strongCouplingRemainder]
  field_simp [hhbar, hm, hlam]
  ring

/-- Exact difference between `strongCouplingLimitOp` and `intermediateWavenumberLimitOp`
(quantifying the `-4 p̃_z / σ̃` term dropped in Eq. 53). -/
theorem strongCouplingLimitOp_sub_intermediateWavenumberLimitOp {sigmaTilde : ℝ}
    (hsigma : sigmaTilde ≠ 0) (pzTilde : ℝ) (l : ℤ)
    (rTilde rhoTilde rhoTilde' rhoTilde'' : ℝ) :
    strongCouplingLimitOp sigmaTilde pzTilde l rTilde rhoTilde rhoTilde' rhoTilde'' -
      intermediateWavenumberLimitOp sigmaTilde l rTilde rhoTilde rhoTilde' rhoTilde'' =
    -(sigmaTilde * pzTilde / 2) * rTilde ^ 2 * rhoTilde := by
  simp only [strongCouplingLimitOp, intermediateWavenumberLimitOp, dimlessRadialOp]
  field_simp [hsigma]
  ring

/-- Combined remainder separating `dimlessRadialOp` from `intermediateWavenumberLimitOp`. -/
theorem dimlessRadialOp_sub_intermediateWavenumberLimitOp {sigmaTilde : ℝ}
    (hsigma : sigmaTilde ≠ 0) (pzTilde deltaSc : ℝ) (l : ℤ)
    (rTilde rhoTilde rhoTilde' rhoTilde'' : ℝ) :
    dimlessRadialOp sigmaTilde pzTilde deltaSc l rTilde rhoTilde rhoTilde' rhoTilde'' -
      intermediateWavenumberLimitOp sigmaTilde l rTilde rhoTilde rhoTilde' rhoTilde'' =
    ((sigmaTilde ^ 2 / 8) * deltaSc - sigmaTilde * pzTilde / 2) * rTilde ^ 2 * rhoTilde := by
  simp only [dimlessRadialOp, intermediateWavenumberLimitOp]
  field_simp [hsigma]
  ring

/-- `strongCouplingLimitOp` depends on `(λ, k)` solely through their product `λ * k` (Eq. 52). -/
theorem strongCouplingLimitOp_eq_of_mul_eq {hbar m pz k₁ lam₁ k₂ lam₂ : ℝ}
    (hmul : lam₁ * k₁ = lam₂ * k₂) (l : ℤ) (rTilde rhoTilde rhoTilde' rhoTilde'' : ℝ) :
    strongCouplingLimitOp (dimlessSigma hbar m k₁ lam₁) (dimlessPz hbar m pz) l
      rTilde rhoTilde rhoTilde' rhoTilde'' =
    strongCouplingLimitOp (dimlessSigma hbar m k₂ lam₂) (dimlessPz hbar m pz) l
      rTilde rhoTilde rhoTilde' rhoTilde'' := by
  rw [dimlessSigma_eq_of_mul_eq hmul]

/-- `intermediateWavenumberLimitOp` depends on `(λ, k)` solely through `λ * k` and is
independent of `p_z` (Eq. 53). -/
theorem intermediateWavenumberLimitOp_eq_of_mul_eq {hbar m k₁ lam₁ k₂ lam₂ : ℝ}
    (hmul : lam₁ * k₁ = lam₂ * k₂) (l : ℤ) (rTilde rhoTilde rhoTilde' rhoTilde'' : ℝ) :
    intermediateWavenumberLimitOp (dimlessSigma hbar m k₁ lam₁) l
      rTilde rhoTilde rhoTilde' rhoTilde'' =
    intermediateWavenumberLimitOp (dimlessSigma hbar m k₂ lam₂) l
      rTilde rhoTilde rhoTilde' rhoTilde'' := by
  rw [dimlessSigma_eq_of_mul_eq hmul]

/-- Pure quartic radial differential operator governing highly excited states (`n ≫ |l|`) in the
intermediate-wavenumber strong-coupling regime (lines 760–762). -/
def pureQuarticRadialOp (sigmaTilde : ℝ) (l : ℤ)
    (rTilde rhoTilde rhoTilde' rhoTilde'' : ℝ) : ℝ :=
  -(1 / 2 : ℝ) * (rhoTilde'' + (1 / rTilde) * rhoTilde' - ((l : ℝ) ^ 2 / rTilde ^ 2) * rhoTilde) +
    (sigmaTilde ^ 2 / 8) * rTilde ^ 4 * rhoTilde

/-- Difference between `intermediateWavenumberLimitOp` and `pureQuarticRadialOp`, isolating the
subleading quadratic potential and rotational shift `((σ̃² / 8) r̃² + l σ̃ / 2) ρ̃`. -/
theorem intermediateWavenumberLimitOp_sub_pureQuarticRadialOp (sigmaTilde : ℝ) (l : ℤ)
    (rTilde rhoTilde rhoTilde' rhoTilde'' : ℝ) :
    intermediateWavenumberLimitOp sigmaTilde l rTilde rhoTilde rhoTilde' rhoTilde'' -
      pureQuarticRadialOp sigmaTilde l rTilde rhoTilde rhoTilde' rhoTilde'' =
    ((sigmaTilde ^ 2 / 8) * rTilde ^ 2 + (l : ℝ) * sigmaTilde / 2) * rhoTilde := by
  simp only [intermediateWavenumberLimitOp, dimlessRadialOp, pureQuarticRadialOp]
  ring

/-- Exact operator rescaling of `pureQuarticRadialOp` under `r̃ = σ̃^(-1/3) s`: the entire
operator scales homogeneously by `σ̃^(2/3)` (lines 760–762). -/
theorem pureQuarticRadialOp_rescaled {sigmaTilde s : ℝ} (hsigma : 0 < sigmaTilde) (hs : 0 < s)
    (l : ℤ) (rhoHat rhoHat' rhoHat'' : ℝ) :
    pureQuarticRadialOp sigmaTilde l (sigmaTilde ^ (-(1 / 3 : ℝ)) * s) rhoHat
      (sigmaTilde ^ (1 / 3 : ℝ) * rhoHat') (sigmaTilde ^ (2 / 3 : ℝ) * rhoHat'') =
    sigmaTilde ^ (2 / 3 : ℝ) * pureQuarticRadialOp 1 l s rhoHat rhoHat' rhoHat'' := by
  have hs_ne : s ≠ 0 := hs.ne'
  have hp_neg : sigmaTilde ^ (-(1 / 3 : ℝ)) = (sigmaTilde ^ (1 / 3 : ℝ))⁻¹ :=
    Real.rpow_neg hsigma.le (1 / 3 : ℝ)
  have hp_two : sigmaTilde ^ (2 / 3 : ℝ) = (sigmaTilde ^ (1 / 3 : ℝ)) ^ 2 := by
    have h2 : (2 / 3 : ℝ) = (1 / 3 : ℝ) + (1 / 3 : ℝ) := by norm_num
    rw [h2, Real.rpow_add hsigma, sq]
  have hp_sq : sigmaTilde ^ 2 = (sigmaTilde ^ (1 / 3 : ℝ)) ^ 6 := by
    have h6 : (2 : ℝ) = ((1 / 3 : ℝ) * (6 : ℕ)) := by norm_num
    calc
      sigmaTilde ^ 2 = sigmaTilde ^ (2 : ℝ) := by norm_cast
      _ = sigmaTilde ^ ((1 / 3 : ℝ) * (6 : ℕ)) := by rw [← h6]
      _ = (sigmaTilde ^ (1 / 3 : ℝ)) ^ 6 := Real.rpow_mul_natCast hsigma.le _ 6
  have hp_pos : sigmaTilde ^ (1 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hsigma _).ne'
  simp only [pureQuarticRadialOp, hp_neg, hp_two, hp_sq]
  field_simp [hs_ne, hp_pos]

/-- **Pure quartic `(λ k)^(2/3)` dispersion scaling law** (lines 760–762): for `σ̃ > 0` and
`s > 0`, rescaling `r̃ = σ̃^(-1/3) s` transforms
`pureQuarticRadialOp σ̃ l r̃ ρ (σ̃^(1/3) ρ̂') (σ̃^(2/3) ρ̂'')` eigenvalue equations into
unit-coupling equations with rescaled eigenvalue `σ̃^(-2/3) ε`. -/
theorem pureQuartic_two_thirds_scaling {sigmaTilde s : ℝ} (hsigma : 0 < sigmaTilde) (hs : 0 < s)
    (l : ℤ) (eps rho rhoHat' rhoHat'' : ℝ) :
    pureQuarticRadialOp sigmaTilde l (sigmaTilde ^ (-(1 / 3 : ℝ)) * s) rho
      (sigmaTilde ^ (1 / 3 : ℝ) * rhoHat') (sigmaTilde ^ (2 / 3 : ℝ) * rhoHat'') = eps * rho ↔
    pureQuarticRadialOp 1 l s rho rhoHat' rhoHat'' =
      (sigmaTilde ^ (-(2 / 3 : ℝ)) * eps) * rho := by
  have hpow_pos : 0 < sigmaTilde ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hsigma _
  have hpow_ne : sigmaTilde ^ (2 / 3 : ℝ) ≠ 0 := hpow_pos.ne'
  have hpow_neg : sigmaTilde ^ (-(2 / 3 : ℝ)) = (sigmaTilde ^ (2 / 3 : ℝ))⁻¹ :=
    Real.rpow_neg hsigma.le (2 / 3 : ℝ)
  rw [pureQuarticRadialOp_rescaled hsigma hs, hpow_neg]
  constructor
  · intro h
    calc
      pureQuarticRadialOp 1 l s rho rhoHat' rhoHat''
          = (sigmaTilde ^ (2 / 3 : ℝ))⁻¹ *
              (sigmaTilde ^ (2 / 3 : ℝ) * pureQuarticRadialOp 1 l s rho rhoHat' rhoHat'') := by
            rw [inv_mul_cancel_left₀ hpow_ne]
      _ = (sigmaTilde ^ (2 / 3 : ℝ))⁻¹ * (eps * rho) := by rw [h]
      _ = ((sigmaTilde ^ (2 / 3 : ℝ))⁻¹ * eps) * rho := by ring
  · intro h
    calc
      sigmaTilde ^ (2 / 3 : ℝ) * pureQuarticRadialOp 1 l s rho rhoHat' rhoHat''
          = sigmaTilde ^ (2 / 3 : ℝ) * (((sigmaTilde ^ (2 / 3 : ℝ))⁻¹ * eps) * rho) := by rw [h]
      _ = (sigmaTilde ^ (2 / 3 : ℝ) * (sigmaTilde ^ (2 / 3 : ℝ))⁻¹) * (eps * rho) := by ring
      _ = eps * rho := by rw [mul_inv_cancel₀ hpow_ne, one_mul]

/-- Explicit `(λ k)^(2/3)` eigenvalue scaling formula: if `ρ ≠ 0` solves the pure quartic
eigenvalue equation at coupling `σ̃ = λ k m³ / ħ > 0` with eigenvalue `ε` and at unit coupling
with eigenvalue `ε̂`, then `ε = (λ k m³ / ħ)^(2/3) ε̂` (lines 760–762). -/
theorem pureQuartic_two_thirds_dispersion {hbar m k lam s eps epsHat rho rhoHat' rhoHat'' : ℝ}
    (hhbar : 0 < hbar) (hm : 0 < m) (hk : 0 < k) (hlam : 0 < lam) (hs : 0 < s)
    (hrho : rho ≠ 0) (l : ℤ)
    (heig : pureQuarticRadialOp (dimlessSigma hbar m k lam) l
      ((dimlessSigma hbar m k lam) ^ (-(1 / 3 : ℝ)) * s) rho
      ((dimlessSigma hbar m k lam) ^ (1 / 3 : ℝ) * rhoHat')
      ((dimlessSigma hbar m k lam) ^ (2 / 3 : ℝ) * rhoHat'') = eps * rho)
    (hunit : pureQuarticRadialOp 1 l s rho rhoHat' rhoHat'' = epsHat * rho) :
    eps = (lam * k * m ^ 3 / hbar) ^ (2 / 3 : ℝ) * epsHat := by
  have hsigma : 0 < dimlessSigma hbar m k lam := dimlessSigma_pos hhbar hm hk hlam
  have hscaled := (pureQuartic_two_thirds_scaling hsigma hs l eps rho rhoHat' rhoHat'').mp heig
  rw [hunit] at hscaled
  have heq : epsHat = (dimlessSigma hbar m k lam) ^ (-(2 / 3 : ℝ)) * eps :=
    mul_right_cancel₀ hrho hscaled
  have hpow_ne : (dimlessSigma hbar m k lam) ^ (2 / 3 : ℝ) ≠ 0 :=
    (Real.rpow_pos_of_pos hsigma _).ne'
  rw [heq, Real.rpow_neg hsigma.le (2 / 3 : ℝ)]
  change eps = dimlessSigma hbar m k lam ^ (2 / 3 : ℝ) *
    ((dimlessSigma hbar m k lam ^ (2 / 3 : ℝ))⁻¹ * eps)
  rw [← mul_assoc, mul_inv_cancel₀ hpow_ne, one_mul]

end

end Papers.arxiv_2312_13122
