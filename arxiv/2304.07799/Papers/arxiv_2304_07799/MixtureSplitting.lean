module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chao Zhang, Lifeng Wang, "On the
   computation of thermo-relaxing multi-component flows with the Baer-Nunziato model",
   arXiv:2304.07799 (v1), https://arxiv.org/abs/2304.07799v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.CompressibleEuler.EntropyPair
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two-Phase Baer–Nunziato Mixture Variables and Velocity Splitting

Formalizes the algebraic definitions and structural identities for two-component compressible
Baer–Nunziato flows in Section 2 of Chao Zhang and Lifeng Wang,
*On the computation of thermo-relaxing multi-component flows with the Baer-Nunziato model*,
`arXiv:2304.07799v1`.

## Main declarations

- `Papers.arxiv_2304_07799.otherIdx`: conjugate component index $k^* \in \mathrm{Fin}\,2$.
- `Papers.arxiv_2304_07799.mixtureDensity`, `Papers.arxiv_2304_07799.massFraction`:
  mixture density $\rho = \sum_{k=0}^1 \alpha_k \rho_k$ and mass fractions
  $y_k = \alpha_k \rho_k / \rho$.
- `Papers.arxiv_2304_07799.massMeanVelocity`, `Papers.arxiv_2304_07799.diffusionVelocity`,
  `Papers.arxiv_2304_07799.diffusionFlux`: mass-weighted velocity $\mathbf{u}$, diffusion
  velocity $\mathbf{w}_k = \mathbf{u}_k - \mathbf{u}$, and diffusion flux
  $\mathbf{J}_k = \alpha_k \rho_k \mathbf{w}_k$ with $\mathbf{J}_0 + \mathbf{J}_1 = \mathbf{0}$.
- `Papers.arxiv_2304_07799.interfacialPressure`, `Papers.arxiv_2304_07799.interfacialStress`,
  `Papers.arxiv_2304_07799.interfacialTotalStress`: interfacial closure variables.
- `Papers.arxiv_2304_07799.phaseTotalEnergy`, `Papers.arxiv_2304_07799.advectiveTotalEnergy`,
  `Papers.arxiv_2304_07799.diffusiveTotalEnergy`: kinetic and total energy decomposition.
- `Papers.arxiv_2304_07799.deformationRate`, `Papers.arxiv_2304_07799.phaseViscousStress`,
  `Papers.arxiv_2304_07799.viscousDissipation`: Newtonian viscous stress splitting,
  non-negativity of viscous dissipation $\mathcal{S}_k \ge 0$ for $d \le 3$, and the 4D
  counterexample `Papers.arxiv_2304_07799.viscousDissipation_four_dim_counterexample`.
- `Papers.arxiv_2304_07799.baroDiffusionCoeff`: Kagan–Tang two-component baro-diffusion
  coefficient $D_{pk}$ with antisymmetry and sign properties.

## Source correspondence

- Section 2.1 (`apssamp.tex`, lines 244–296): two-phase mixture density, mass fractions,
  interfacial pressure/stress, phase total energy, and Newtonian viscous stress.
- Section 2.2 (`apssamp.tex`, lines 298–340): velocity splitting $\mathbf{u}_k = \mathbf{u} +
  \mathbf{w}_k$, diffusion flux conservation, energy decomposition, and stress splitting.
- Section 2.3 (`apssamp.tex`, line 383): mixture advective total energy $E_a = \sum y_k E_{ak}$.
- Section 2.4 (`apssamp.tex`, eq. `eq:Dpk`, lines 480–483) and Section 4.1 (lines 662–664):
  baro-diffusion coefficient $D_{pk}$ and Carbon–Deuterium sign property.

## Formalization Notes

- Spatial dimension guard in `viscousDissipation_nonneg` (`apssamp.tex`, eq. `eq:newton_vis`,
  line 277; Appendix, line 875): the Newtonian viscous stress uses the 3D Stokes bulk trace
  coefficient $-2/3$, which is implicit for physical space dimensions $d \le 3$. In dimension
  $d = 4$ with $\mu_b = 0$, $\mu = 1$, and isotropic strain $\nabla \mathbf{u} = \mathbf{I}$,
  viscous dissipation evaluates to $-8/3 < 0$ (`viscousDissipation_four_dim_counterexample`), so
  `hd : d ≤ 3` is sharp and necessary.
-/

public section

namespace Papers.arxiv_2304_07799

noncomputable section

open scoped InnerProductSpace Matrix

/-! ### 1. Component Indexing and Mixture State Variables -/

/-- Conjugate component index $k^* \in \mathrm{Fin}\,2$ ($0^* = 1$, $1^* = 0$). -/
@[nolint defsWithUnderscore]
def otherIdx (k : Fin 2) : Fin 2 := 1 - k

theorem otherIdx_def (k : Fin 2) : otherIdx k = 1 - k := by rfl

@[simp]
theorem otherIdx_zero : otherIdx 0 = 1 := by rfl

@[simp]
theorem otherIdx_one : otherIdx 1 = 0 := by rfl

@[simp]
theorem otherIdx_otherIdx (k : Fin 2) : otherIdx (otherIdx k) = k := by
  fin_cases k <;> rfl

theorem otherIdx_ne (k : Fin 2) : otherIdx k ≠ k := by
  fin_cases k <;> decide

/-- Mixture density $\rho = \alpha_0 \rho_0 + \alpha_1 \rho_1$. -/
@[nolint defsWithUnderscore]
def mixtureDensity (α ρ : Fin 2 → ℝ) : ℝ :=
  α 0 * ρ 0 + α 1 * ρ 1

theorem mixtureDensity_def (α ρ : Fin 2 → ℝ) :
    mixtureDensity α ρ = α 0 * ρ 0 + α 1 * ρ 1 := by rfl

theorem mixtureDensity_eq_sum (α ρ : Fin 2 → ℝ) :
    mixtureDensity α ρ = ∑ k : Fin 2, α k * ρ k := by
  simp [mixtureDensity_def, Fin.sum_univ_two]

/-- Component mass fraction $y_k = \alpha_k \rho_k / \rho$. -/
@[nolint defsWithUnderscore]
def massFraction (α ρ : Fin 2 → ℝ) (k : Fin 2) : ℝ :=
  α k * ρ k / mixtureDensity α ρ

theorem massFraction_def (α ρ : Fin 2 → ℝ) (k : Fin 2) :
    massFraction α ρ k = α k * ρ k / mixtureDensity α ρ := by rfl

/-- When the mixture density is nonzero, the two component mass fractions sum to $1$. -/
theorem massFraction_zero_add_one {α ρ : Fin 2 → ℝ} (hρ : mixtureDensity α ρ ≠ 0) :
    massFraction α ρ 0 + massFraction α ρ 1 = 1 := by
  simp only [massFraction_def, mixtureDensity_def] at hρ ⊢
  field_simp [hρ]

/-- Mass fractions are non-negative when volume fractions and phase densities are non-negative. -/
theorem massFraction_nonneg {α ρ : Fin 2 → ℝ} (hα : ∀ k, 0 ≤ α k) (hρ : ∀ k, 0 ≤ ρ k)
    (k : Fin 2) : 0 ≤ massFraction α ρ k := by
  rw [massFraction_def]
  exact div_nonneg (mul_nonneg (hα k) (hρ k))
    (add_nonneg (mul_nonneg (hα 0) (hρ 0)) (mul_nonneg (hα 1) (hρ 1)))

/-! ### 2. Velocity Splitting and Diffusion Flux Conservation -/

/-- Mass-weighted mean velocity $\mathbf{u} = y_0 \mathbf{u}_0 + y_1 \mathbf{u}_1$. -/
@[nolint defsWithUnderscore]
def massMeanVelocity {d : ℕ} (α ρ : Fin 2 → ℝ)
    (u : Fin 2 → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  massFraction α ρ 0 • u 0 + massFraction α ρ 1 • u 1

theorem massMeanVelocity_def {d : ℕ} (α ρ : Fin 2 → ℝ)
    (u : Fin 2 → EuclideanSpace ℝ (Fin d)) :
    massMeanVelocity α ρ u = massFraction α ρ 0 • u 0 + massFraction α ρ 1 • u 1 := by rfl

/-- Component diffusion velocity $\mathbf{w}_k = \mathbf{u}_k - \mathbf{u}$. -/
@[nolint defsWithUnderscore]
def diffusionVelocity {d : ℕ} (α ρ : Fin 2 → ℝ)
    (u : Fin 2 → EuclideanSpace ℝ (Fin d)) (k : Fin 2) : EuclideanSpace ℝ (Fin d) :=
  u k - massMeanVelocity α ρ u

theorem diffusionVelocity_def {d : ℕ} (α ρ : Fin 2 → ℝ)
    (u : Fin 2 → EuclideanSpace ℝ (Fin d)) (k : Fin 2) :
    diffusionVelocity α ρ u k = u k - massMeanVelocity α ρ u := by rfl

/-- Component velocity recovery $\mathbf{u}_k = \mathbf{u} + \mathbf{w}_k$. -/
theorem vel_eq_massMeanVelocity_add_diffusionVelocity {d : ℕ} (α ρ : Fin 2 → ℝ)
    (u : Fin 2 → EuclideanSpace ℝ (Fin d)) (k : Fin 2) :
    u k = massMeanVelocity α ρ u + diffusionVelocity α ρ u k := by
  simp [diffusionVelocity_def]

/-- Diffusive mass flux $\mathbf{J}_k = \alpha_k \rho_k \mathbf{w}_k$. -/
@[nolint defsWithUnderscore]
def diffusionFlux {d : ℕ} (α ρ : Fin 2 → ℝ)
    (u : Fin 2 → EuclideanSpace ℝ (Fin d)) (k : Fin 2) : EuclideanSpace ℝ (Fin d) :=
  (α k * ρ k) • diffusionVelocity α ρ u k

theorem diffusionFlux_def {d : ℕ} (α ρ : Fin 2 → ℝ)
    (u : Fin 2 → EuclideanSpace ℝ (Fin d)) (k : Fin 2) :
    diffusionFlux α ρ u k = (α k * ρ k) • diffusionVelocity α ρ u k := by rfl

/-- Conservation of total diffusive mass flux: $\mathbf{J}_0 + \mathbf{J}_1 = \mathbf{0}$
whenever $\rho \ne 0$. -/
theorem diffusionFlux_zero_add_one {d : ℕ} {α ρ : Fin 2 → ℝ}
    (u : Fin 2 → EuclideanSpace ℝ (Fin d)) (hρ : mixtureDensity α ρ ≠ 0) :
    diffusionFlux α ρ u 0 + diffusionFlux α ρ u 1 = 0 := by
  simp only [diffusionFlux_def, diffusionVelocity_def, massMeanVelocity_def, massFraction_def,
    smul_sub, smul_add, smul_smul]
  have h0 : (α 0 * ρ 0) * (α 0 * ρ 0 / mixtureDensity α ρ) +
      (α 1 * ρ 1) * (α 0 * ρ 0 / mixtureDensity α ρ) = α 0 * ρ 0 := by
    have : (α 0 * ρ 0 + α 1 * ρ 1) / mixtureDensity α ρ = 1 :=
      div_self hρ
    calc
      (α 0 * ρ 0) * (α 0 * ρ 0 / mixtureDensity α ρ) +
          (α 1 * ρ 1) * (α 0 * ρ 0 / mixtureDensity α ρ)
        = (α 0 * ρ 0) * ((α 0 * ρ 0 + α 1 * ρ 1) / mixtureDensity α ρ) := by ring
      _ = α 0 * ρ 0 * 1 := by rw [this]
      _ = α 0 * ρ 0 := mul_one _
  have h1 : (α 0 * ρ 0) * (α 1 * ρ 1 / mixtureDensity α ρ) +
      (α 1 * ρ 1) * (α 1 * ρ 1 / mixtureDensity α ρ) = α 1 * ρ 1 := by
    have : (α 0 * ρ 0 + α 1 * ρ 1) / mixtureDensity α ρ = 1 :=
      div_self hρ
    calc
      (α 0 * ρ 0) * (α 1 * ρ 1 / mixtureDensity α ρ) +
          (α 1 * ρ 1) * (α 1 * ρ 1 / mixtureDensity α ρ)
        = (α 1 * ρ 1) * ((α 0 * ρ 0 + α 1 * ρ 1) / mixtureDensity α ρ) := by ring
      _ = α 1 * ρ 1 * 1 := by rw [this]
      _ = α 1 * ρ 1 := mul_one _
  ext i
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul]
  have h0' := congrArg (· * (u 0).ofLp i) h0
  have h1' := congrArg (· * (u 1).ofLp i) h1
  dsimp only at h0' h1'
  linarith

/-- Mass-weighted diffusion velocities cancel: $y_0 \mathbf{w}_0 + y_1 \mathbf{w}_1 = \mathbf{0}$
whenever $\rho \ne 0$. -/
theorem massFraction_smul_diffusionVelocity_sum {d : ℕ} {α ρ : Fin 2 → ℝ}
    (u : Fin 2 → EuclideanSpace ℝ (Fin d)) (hρ : mixtureDensity α ρ ≠ 0) :
    massFraction α ρ 0 • diffusionVelocity α ρ u 0 +
      massFraction α ρ 1 • diffusionVelocity α ρ u 1 = 0 := by
  have hJ := diffusionFlux_zero_add_one u hρ
  have hsmul := congrArg ((mixtureDensity α ρ)⁻¹ • ·) hJ
  simp only [smul_add, smul_zero, diffusionFlux_def, smul_smul] at hsmul
  have hc0 : (mixtureDensity α ρ)⁻¹ * (α 0 * ρ 0) = massFraction α ρ 0 := by
    rw [massFraction_def, div_eq_inv_mul]
  have hc1 : (mixtureDensity α ρ)⁻¹ * (α 1 * ρ 1) = massFraction α ρ 1 := by
    rw [massFraction_def, div_eq_inv_mul]
  rw [hc0, hc1] at hsmul
  exact hsmul

/-! ### 3. Interfacial Variables and Pressure-Difference Identities -/

/-- Interfacial pressure $p_I = \alpha_0 p_0 + \alpha_1 p_1$. -/
@[nolint defsWithUnderscore]
def interfacialPressure (α p : Fin 2 → ℝ) : ℝ :=
  α 0 * p 0 + α 1 * p 1

theorem interfacialPressure_def (α p : Fin 2 → ℝ) :
    interfacialPressure α p = α 0 * p 0 + α 1 * p 1 := by rfl

/-- Under volume-fraction saturation $\alpha_0 + \alpha_1 = 1$,
$p_k - p_I = \alpha_{k^*} (p_k - p_{k^*})$. -/
theorem phase_sub_interfacialPressure {α p : Fin 2 → ℝ} (hα : α 0 + α 1 = 1) (k : Fin 2) :
    p k - interfacialPressure α p = α (otherIdx k) * (p k - p (otherIdx k)) := by
  fin_cases k
  · simp only [interfacialPressure_def]
    calc
      p 0 - (α 0 * p 0 + α 1 * p 1) = (1 - α 0) * p 0 - α 1 * p 1 := by ring
      _ = α 1 * p 0 - α 1 * p 1 := by rw [show 1 - α 0 = α 1 by linarith]
      _ = α 1 * (p 0 - p 1) := by ring
  · simp only [interfacialPressure_def]
    calc
      p 1 - (α 0 * p 0 + α 1 * p 1) = (1 - α 1) * p 1 - α 0 * p 0 := by ring
      _ = α 0 * p 1 - α 0 * p 0 := by rw [show 1 - α 1 = α 0 by linarith]
      _ = α 0 * (p 1 - p 0) := by ring

/-- Interfacial viscous stress tensor $\boldsymbol{\tau}_I = \alpha_0 \boldsymbol{\tau}_0 +
\alpha_1 \boldsymbol{\tau}_1$. -/
@[nolint defsWithUnderscore]
def interfacialStress {d : ℕ} (α : Fin 2 → ℝ)
    (τ : Fin 2 → Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  α 0 • τ 0 + α 1 • τ 1

theorem interfacialStress_def {d : ℕ} (α : Fin 2 → ℝ)
    (τ : Fin 2 → Matrix (Fin d) (Fin d) ℝ) :
    interfacialStress α τ = α 0 • τ 0 + α 1 • τ 1 := by rfl

/-- Interfacial total stress tensor $\mathbf{T}_I = -p_I \mathbf{I} + \boldsymbol{\tau}_I$. -/
@[nolint defsWithUnderscore]
def interfacialTotalStress {d : ℕ} (α p : Fin 2 → ℝ)
    (τ : Fin 2 → Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  (-interfacialPressure α p) • (1 : Matrix (Fin d) (Fin d) ℝ) + interfacialStress α τ

theorem interfacialTotalStress_def {d : ℕ} (α p : Fin 2 → ℝ)
    (τ : Fin 2 → Matrix (Fin d) (Fin d) ℝ) :
    interfacialTotalStress α p τ =
      (-interfacialPressure α p) • (1 : Matrix (Fin d) (Fin d) ℝ) + interfacialStress α τ := by rfl

/-! ### 4. Total Energy Splitting into Advective and Diffusive Parts -/

/-- Phase specific total energy $E_k = e_k + \frac{1}{2} \|\mathbf{u}_k\|^2$. -/
@[nolint defsWithUnderscore]
def phaseTotalEnergy {d : ℕ} (e : ℝ) (uk : EuclideanSpace ℝ (Fin d)) : ℝ :=
  e + (1 / 2 : ℝ) * ‖uk‖ ^ 2

theorem phaseTotalEnergy_def {d : ℕ} (e : ℝ) (uk : EuclideanSpace ℝ (Fin d)) :
    phaseTotalEnergy e uk = e + (1 / 2 : ℝ) * ‖uk‖ ^ 2 := by rfl

/-- Advective phase specific total energy $E_{ak} = e_k + \frac{1}{2} \|\mathbf{u}\|^2$. -/
@[nolint defsWithUnderscore]
def advectiveTotalEnergy {d : ℕ} (e : ℝ) (u : EuclideanSpace ℝ (Fin d)) : ℝ :=
  e + (1 / 2 : ℝ) * ‖u‖ ^ 2

theorem advectiveTotalEnergy_def {d : ℕ} (e : ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    advectiveTotalEnergy e u = e + (1 / 2 : ℝ) * ‖u‖ ^ 2 := by rfl

/-- Diffusive phase specific energy increment
$E_{wk} = \langle \mathbf{u}, \mathbf{w}_k \rangle + \frac{1}{2} \|\mathbf{w}_k\|^2$. -/
@[nolint defsWithUnderscore]
def diffusiveTotalEnergy {d : ℕ} (u wk : EuclideanSpace ℝ (Fin d)) : ℝ :=
  inner ℝ u wk + (1 / 2 : ℝ) * ‖wk‖ ^ 2

theorem diffusiveTotalEnergy_def {d : ℕ} (u wk : EuclideanSpace ℝ (Fin d)) :
    diffusiveTotalEnergy u wk = inner ℝ u wk + (1 / 2 : ℝ) * ‖wk‖ ^ 2 := by rfl

/-- Exact energy decomposition $E_k = E_{ak} + E_{wk}$ for $\mathbf{u}_k = \mathbf{u} +
\mathbf{w}_k$. -/
theorem phaseTotalEnergy_eq_advective_add_diffusive {d : ℕ} (e : ℝ)
    (u wk : EuclideanSpace ℝ (Fin d)) :
    phaseTotalEnergy e (u + wk) = advectiveTotalEnergy e u + diffusiveTotalEnergy u wk := by
  simp only [phaseTotalEnergy_def, advectiveTotalEnergy_def, diffusiveTotalEnergy_def]
  rw [norm_add_sq_real]
  ring

/-- Mixture advective total energy $E_a = y_0 E_{a0} + y_1 E_{a1}$. -/
@[nolint defsWithUnderscore]
def mixtureAdvectiveEnergy {d : ℕ} (α ρ e : Fin 2 → ℝ)
    (u : EuclideanSpace ℝ (Fin d)) : ℝ :=
  massFraction α ρ 0 * advectiveTotalEnergy (e 0) u +
    massFraction α ρ 1 * advectiveTotalEnergy (e 1) u

theorem mixtureAdvectiveEnergy_def {d : ℕ} (α ρ e : Fin 2 → ℝ)
    (u : EuclideanSpace ℝ (Fin d)) :
    mixtureAdvectiveEnergy α ρ e u =
      massFraction α ρ 0 * advectiveTotalEnergy (e 0) u +
        massFraction α ρ 1 * advectiveTotalEnergy (e 1) u := by rfl

/-- Total mixture energy equals $\rho E_a$ plus the diffusive kinetic energy
$\frac{1}{2}\sum_{k=0}^1 \alpha_k \rho_k \|\mathbf{w}_k\|^2$ (the cross term vanishes). -/
theorem sum_partial_totalEnergy_eq {d : ℕ} {α ρ e : Fin 2 → ℝ}
    (u : Fin 2 → EuclideanSpace ℝ (Fin d)) (hρ : mixtureDensity α ρ ≠ 0) :
    α 0 * ρ 0 * phaseTotalEnergy (e 0) (u 0) + α 1 * ρ 1 * phaseTotalEnergy (e 1) (u 1) =
      mixtureDensity α ρ * mixtureAdvectiveEnergy α ρ e (massMeanVelocity α ρ u) +
        (1 / 2 : ℝ) * (α 0 * ρ 0 * ‖diffusionVelocity α ρ u 0‖ ^ 2 +
          α 1 * ρ 1 * ‖diffusionVelocity α ρ u 1‖ ^ 2) := by
  have hu0 : u 0 = massMeanVelocity α ρ u + diffusionVelocity α ρ u 0 :=
    vel_eq_massMeanVelocity_add_diffusionVelocity α ρ u 0
  have hu1 : u 1 = massMeanVelocity α ρ u + diffusionVelocity α ρ u 1 :=
    vel_eq_massMeanVelocity_add_diffusionVelocity α ρ u 1
  rw [hu0, hu1, phaseTotalEnergy_eq_advective_add_diffusive,
    phaseTotalEnergy_eq_advective_add_diffusive]
  simp only [mixtureAdvectiveEnergy_def, massFraction_def, diffusiveTotalEnergy_def]
  have hcross : inner ℝ (massMeanVelocity α ρ u)
      (diffusionFlux α ρ u 0 + diffusionFlux α ρ u 1) = 0 := by
    rw [diffusionFlux_zero_add_one u hρ, inner_zero_right]
  simp only [inner_add_right, diffusionFlux_def, real_inner_smul_right] at hcross
  have hm0 : mixtureDensity α ρ * (α 0 * ρ 0 / mixtureDensity α ρ *
      advectiveTotalEnergy (e 0) (massMeanVelocity α ρ u)) =
      α 0 * ρ 0 * advectiveTotalEnergy (e 0) (massMeanVelocity α ρ u) := by
    field_simp [hρ]
  have hm1 : mixtureDensity α ρ * (α 1 * ρ 1 / mixtureDensity α ρ *
      advectiveTotalEnergy (e 1) (massMeanVelocity α ρ u)) =
      α 1 * ρ 1 * advectiveTotalEnergy (e 1) (massMeanVelocity α ρ u) := by
    field_simp [hρ]
  rw [mul_add]
  linarith [hm0, hm1]

/-! ### 5. Newtonian Viscous Stress Tensor and Dissipation -/

/-- Strain-rate (deformation rate) tensor $\overline{\overline{D}} = \frac{1}{2}(\nabla\mathbf{u}
+ (\nabla\mathbf{u})^T)$. -/
@[nolint defsWithUnderscore]
def deformationRate {d : ℕ} (gradU : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  (1 / 2 : ℝ) • (gradU + gradUᵀ)

theorem deformationRate_def {d : ℕ} (gradU : Matrix (Fin d) (Fin d) ℝ) :
    deformationRate gradU = (1 / 2 : ℝ) • (gradU + gradUᵀ) := by rfl

@[simp]
theorem deformationRate_apply {d : ℕ} (gradU : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    deformationRate gradU i j = (1 / 2 : ℝ) * (gradU i j + gradU j i) := by rfl

/-- Phase Newtonian viscous stress tensor
$\overline{\overline{\tau}}_k = 2\mu_k \overline{\overline{D}}_k +
(\mu_{b,k} - \frac{2}{3}\mu_k)(\nabla \cdot \mathbf{u}_k)\mathbf{I}$. -/
@[nolint defsWithUnderscore]
def phaseViscousStress {d : ℕ} (μ μb : ℝ) (gradU : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  (2 : ℝ) • (μ • deformationRate gradU) +
    ((μb - (2 / 3 : ℝ) * μ) * gradU.trace) • (1 : Matrix (Fin d) (Fin d) ℝ)

theorem phaseViscousStress_def {d : ℕ} (μ μb : ℝ) (gradU : Matrix (Fin d) (Fin d) ℝ) :
    phaseViscousStress μ μb gradU =
      (2 : ℝ) • (μ • deformationRate gradU) +
        ((μb - (2 / 3 : ℝ) * μ) * gradU.trace) • (1 : Matrix (Fin d) (Fin d) ℝ) := by rfl

@[simp]
theorem phaseViscousStress_apply {d : ℕ} (μ μb : ℝ) (gradU : Matrix (Fin d) (Fin d) ℝ)
    (i j : Fin d) :
    phaseViscousStress μ μb gradU i j =
      μ * (gradU i j + gradU j i) +
        (μb - (2 / 3 : ℝ) * μ) * gradU.trace * (if i = j then 1 else 0) := by
  simp only [phaseViscousStress_def, Matrix.add_apply, Matrix.smul_apply, deformationRate_apply,
    Matrix.one_apply, smul_eq_mul]
  ring

/-- Relation to `CompressibleEuler.newtonianStress` when $\mu \ne 0$. -/
theorem phaseViscousStress_eq_newtonianStress {d : ℕ} {μ μb : ℝ} (hμ : μ ≠ 0)
    (gradU : Matrix (Fin d) (Fin d) ℝ) :
    phaseViscousStress μ μb gradU =
      CompressibleEuler.newtonianStress μ (2 / 3 - μb / μ) gradU := by
  ext i j
  simp only [phaseViscousStress_apply, CompressibleEuler.newtonianStress_apply]
  field_simp [hμ]
  ring

/-- Additive decomposition $\overline{\overline{\tau}}_k = \overline{\overline{\tau}}_{ak} +
\overline{\overline{\tau}}_{wk}$ under $\nabla \mathbf{u}_k = \nabla \mathbf{u} +
\nabla \mathbf{w}_k$. -/
theorem phaseViscousStress_add {d : ℕ} (μ μb : ℝ)
    (gradU gradW : Matrix (Fin d) (Fin d) ℝ) :
    phaseViscousStress μ μb (gradU + gradW) =
      phaseViscousStress μ μb gradU + phaseViscousStress μ μb gradW := by
  ext i j
  simp only [phaseViscousStress_apply, Matrix.add_apply, Matrix.trace_add]
  ring

/-- Viscous dissipation source term
$\mathcal{S}_k = \alpha_k (\overline{\overline{\tau}}_k : \overline{\overline{D}}_k)$. -/
@[nolint defsWithUnderscore]
def viscousDissipation {d : ℕ} (α μ μb : ℝ) (gradU : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  α * ∑ i : Fin d, ∑ j : Fin d, phaseViscousStress μ μb gradU i j * deformationRate gradU i j

theorem viscousDissipation_def {d : ℕ} (α μ μb : ℝ) (gradU : Matrix (Fin d) (Fin d) ℝ) :
    viscousDissipation α μ μb gradU =
      α * ∑ i : Fin d, ∑ j : Fin d,
        phaseViscousStress μ μb gradU i j * deformationRate gradU i j := by
  rfl

/-- Contraction symmetry: $\overline{\overline{\tau}}_k : \overline{\overline{D}}_k =
\overline{\overline{\tau}}_k : \nabla \mathbf{u}_k$. -/
theorem frobenius_phaseViscousStress_deformationRate {d : ℕ} (μ μb : ℝ)
    (gradU : Matrix (Fin d) (Fin d) ℝ) :
    ∑ i : Fin d, ∑ j : Fin d, phaseViscousStress μ μb gradU i j * deformationRate gradU i j =
      ∑ i : Fin d, ∑ j : Fin d, phaseViscousStress μ μb gradU i j * gradU i j := by
  have hswap : ∑ i : Fin d, ∑ j : Fin d,
      phaseViscousStress μ μb gradU i j * gradU j i =
      ∑ i : Fin d, ∑ j : Fin d, phaseViscousStress μ μb gradU i j * gradU i j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [phaseViscousStress_apply]
    by_cases hij : i = j
    · subst hij; ring
    · simp only [hij, Ne.symm hij, ↓reduceIte]; ring
  have hsplit : ∑ i : Fin d, ∑ j : Fin d,
      phaseViscousStress μ μb gradU i j * deformationRate gradU i j =
      (1 / 2 : ℝ) * ((∑ i : Fin d, ∑ j : Fin d, phaseViscousStress μ μb gradU i j * gradU i j) +
        (∑ i : Fin d, ∑ j : Fin d, phaseViscousStress μ μb gradU i j * gradU j i)) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [deformationRate_apply]
    ring
  rw [hsplit, hswap]
  ring

/-- Non-negativity of viscous dissipation $\mathcal{S}_k \ge 0$ in spatial dimension $d \le 3$
whenever $\alpha_k \ge 0$, $\mu_k \ge 0$, and $\mu_{b,k} \ge 0$. -/
theorem viscousDissipation_nonneg {d : ℕ} (hd : d ≤ 3) {α μ μb : ℝ}
    (hα : 0 ≤ α) (hμ : 0 ≤ μ) (hμb : 0 ≤ μb) (gradU : Matrix (Fin d) (Fin d) ℝ) :
    0 ≤ viscousDissipation α μ μb gradU := by
  rw [viscousDissipation_def, frobenius_phaseViscousStress_deformationRate]
  refine mul_nonneg hα ?_
  rcases Nat.eq_zero_or_pos d with rfl | hd0
  · simp
  · rcases eq_or_lt_of_le hμ with rfl | hμ_pos
    · have hsum : ∑ i : Fin d, ∑ j : Fin d,
          phaseViscousStress 0 μb gradU i j * gradU i j = μb * gradU.trace ^ 2 := by
        have h1 : ∑ i : Fin d, ∑ j : Fin d,
            phaseViscousStress 0 μb gradU i j * gradU i j =
            μb * gradU.trace * ∑ i : Fin d, gradU i i := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [phaseViscousStress_apply, zero_mul, zero_add]
          rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hji
            simp [Ne.symm hji]
          · intro hi
            exact absurd (Finset.mem_univ i) hi
        rw [h1]
        simp only [Matrix.trace, Matrix.diag]
        ring
      rw [hsum]
      exact mul_nonneg hμb (sq_nonneg _)
    · rw [phaseViscousStress_eq_newtonianStress hμ_pos.ne']
      refine CompressibleEuler.frobenius_contraction_newtonianStress_nonneg hμ ?_ gradU
      have hd_le : (d : ℝ) ≤ 3 := Nat.cast_le.mpr hd
      have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd0
      have h23 : (2 : ℝ) / 3 ≤ 2 / (d : ℝ) :=
        div_le_div_of_nonneg_left (by norm_num) hd_pos hd_le
      have hdiv : 0 ≤ μb / μ := div_nonneg hμb hμ
      linarith

/-- In spatial dimension $d = 4$ with $\alpha = 1$, $\mu = 1$, zero bulk viscosity
($\mu_b = 0$), and isotropic strain $\nabla \mathbf{u} = \mathbf{I}$, the $-2/3$ Stokes trace
coefficient yields negative viscous dissipation $\mathcal{S} = -8/3 < 0$, showing that $d \le 3$
is sharp for `viscousDissipation_nonneg`. -/
theorem viscousDissipation_four_dim_counterexample :
    viscousDissipation (d := 4) 1 1 0 (1 : Matrix (Fin 4) (Fin 4) ℝ) = -(8 / 3 : ℝ) ∧
      viscousDissipation (d := 4) 1 1 0 (1 : Matrix (Fin 4) (Fin 4) ℝ) < 0 := by
  have hval :
      viscousDissipation (d := 4) 1 1 0 (1 : Matrix (Fin 4) (Fin 4) ℝ) = -(8 / 3 : ℝ) := by
    rw [viscousDissipation_def, frobenius_phaseViscousStress_deformationRate]
    simp only [phaseViscousStress_apply, Matrix.one_apply, Matrix.trace, Matrix.diag,
      Fin.sum_univ_four, Fin.isValue]
    norm_num
  exact ⟨hval, by linarith⟩

/-! ### 6. Kagan–Tang Baro-Diffusion Coefficient -/

/-- Kagan–Tang two-component baro-diffusion coefficient
$D_{pk} = y_k y_{k^*} (M_{k^*} - M_k) (y_0 / M_0 + y_1 / M_1)$. -/
@[nolint defsWithUnderscore]
def baroDiffusionCoeff (y M : Fin 2 → ℝ) (k : Fin 2) : ℝ :=
  y k * y (otherIdx k) * (M (otherIdx k) - M k) * (y 0 / M 0 + y 1 / M 1)

theorem baroDiffusionCoeff_def (y M : Fin 2 → ℝ) (k : Fin 2) :
    baroDiffusionCoeff y M k =
      y k * y (otherIdx k) * (M (otherIdx k) - M k) * (y 0 / M 0 + y 1 / M 1) := by rfl

/-- Baro-diffusion coefficients sum to zero: $D_{p0} + D_{p1} = 0$. -/
theorem baroDiffusionCoeff_zero_add_one (y M : Fin 2 → ℝ) :
    baroDiffusionCoeff y M 0 + baroDiffusionCoeff y M 1 = 0 := by
  simp only [baroDiffusionCoeff_def, otherIdx_zero, otherIdx_one]
  ring

/-- When component $0$ is heavier than component $1$ ($M_0 > M_1 > 0$) and both mass fractions
are positive, $D_{p0} < 0$ and $D_{p1} > 0$. -/
theorem baroDiffusionCoeff_sign {y M : Fin 2 → ℝ}
    (hy0 : 0 < y 0) (hy1 : 0 < y 1) (hM1 : 0 < M 1) (hM01 : M 1 < M 0) :
    baroDiffusionCoeff y M 0 < 0 ∧ 0 < baroDiffusionCoeff y M 1 := by
  have hM0 : 0 < M 0 := lt_trans hM1 hM01
  have hsum : 0 < y 0 / M 0 + y 1 / M 1 :=
    add_pos (div_pos hy0 hM0) (div_pos hy1 hM1)
  have h1 : 0 < baroDiffusionCoeff y M 1 := by
    simp only [baroDiffusionCoeff_def, otherIdx_one]
    exact mul_pos (mul_pos (mul_pos hy1 hy0) (sub_pos.mpr hM01)) hsum
  have h0 : baroDiffusionCoeff y M 0 < 0 := by
    have hsum0 := baroDiffusionCoeff_zero_add_one y M
    linarith
  exact ⟨h0, h1⟩

end

end Papers.arxiv_2304_07799
