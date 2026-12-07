module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. V. Talalov, "The turbulence development
   at its initial stage: a scenario based on the idea of vortices decay", arXiv:2303.05908 (v3),
   https://arxiv.org/abs/2303.05908, DOI: https://doi.org/10.1063/5.0145537. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Tennekes Core Rotation Period, Saffman Core Radius, and Lifetime Cutoffs

Formalization of the Tennekes vortex core rotation period and boundary circulation identities, the
Saffman thin-core vortex radius, the vortex rotation lifetime scale function and its unique global
maximum, and the Heisenberg energy-time integration cutoff from Section 5 of S. V. Talalov,
*"The turbulence development at its initial stage: a scenario based on the idea of vortices decay"*,
`arXiv:2303.05908v3`, proved under standard Lean axioms.

## Main declarations

- **Tennekes vortex rotation period and core circulation**:
  `Papers.arxiv_2303_05908.vortexRotationPeriod`,
  `Papers.arxiv_2303_05908.coreBoundaryCirculation`,
  `Papers.arxiv_2303_05908.coreRotationCirculation`,
  `Papers.arxiv_2303_05908.coreBoundaryCirculation_mul_eq_coreRotationCirculation`,
  `Papers.arxiv_2303_05908.vortexRotationPeriod_eq_rotationLifetime`.
- **Saffman thin-core radius and velocity relation**:
  `Papers.arxiv_2303_05908.saffmanCoreRadius`,
  `Papers.arxiv_2303_05908.saffmanCoreRadius_pos`,
  `Papers.arxiv_2303_05908.saffmanVelocity_eq_ringSpeed`.
- **Lifetime scale function and global maximum**:
  `Papers.arxiv_2303_05908.rotationLifetime`,
  `Papers.arxiv_2303_05908.lifetimeScaleParam`,
  `Papers.arxiv_2303_05908.lifetimeOfScale`,
  `Papers.arxiv_2303_05908.rotationLifetime_saffmanCoreRadius_eq`,
  `Papers.arxiv_2303_05908.maxVortexLifetime`,
  `Papers.arxiv_2303_05908.maxVortexLifetime_pos`,
  `Papers.arxiv_2303_05908.lifetimeOfScale_at_opt`,
  `Papers.arxiv_2303_05908.lifetimeOfScale_le_max`,
  `Papers.arxiv_2303_05908.lifetimeOfScale_eq_max_iff`.
- **Heisenberg energy-time integration cutoff**:
  `Papers.arxiv_2303_05908.lifetimeUpperCutoff`,
  `Papers.arxiv_2303_05908.lifetimeUpperCutoff_eq_max`,
  `Papers.arxiv_2303_05908.lifetimeUpperCutoff_pos`.

## Source correspondence

- `arXiv:2303.05908v3` (`Talalov_2023_revised2.tex`, Section 5):
  - Tennekes core-rotation identities $T = 2\pi / \omega$,
    $\Gamma = 2\pi \mathsf{a} v_a = 2\pi \mathsf{a}^2 \omega$, and
    $\mathsf{t^v} = 4\pi^2 \mathsf{a}^2 / \Gamma$ (`Talalov_2023_revised2.tex:548-556`):
    `Papers.arxiv_2303_05908.vortexRotationPeriod`,
    `Papers.arxiv_2303_05908.coreBoundaryCirculation`,
    `Papers.arxiv_2303_05908.coreRotationCirculation`,
    `Papers.arxiv_2303_05908.coreBoundaryCirculation_mul_eq_coreRotationCirculation`,
    `Papers.arxiv_2303_05908.rotationLifetime`,
    `Papers.arxiv_2303_05908.vortexRotationPeriod_eq_rotationLifetime`.
  - Eq. (31) (`Talalov_2023_revised2.tex:564-567`):
    `Papers.arxiv_2303_05908.saffmanCoreRadius`,
    `Papers.arxiv_2303_05908.saffmanVelocity_eq_ringSpeed`.
  - Lifetime display $F(\eta)$ (`Talalov_2023_revised2.tex:569-572`) and Eq. (32)
    (`Talalov_2023_revised2.tex:575-579`): `Papers.arxiv_2303_05908.lifetimeScaleParam`,
    `Papers.arxiv_2303_05908.lifetimeOfScale`,
    `Papers.arxiv_2303_05908.rotationLifetime_saffmanCoreRadius_eq`,
    `Papers.arxiv_2303_05908.maxVortexLifetime`,
    `Papers.arxiv_2303_05908.lifetimeOfScale_at_opt`,
    `Papers.arxiv_2303_05908.lifetimeOfScale_le_max`,
    `Papers.arxiv_2303_05908.lifetimeOfScale_eq_max_iff`,
    `Papers.arxiv_2303_05908.maxVortexLifetime_pos`.
  - Eq. (33) (`Talalov_2023_revised2.tex:588-595`):
    `Papers.arxiv_2303_05908.lifetimeUpperCutoff`,
    `Papers.arxiv_2303_05908.lifetimeUpperCutoff_eq_max`,
    `Papers.arxiv_2303_05908.lifetimeUpperCutoff_pos`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_05908

/-! ### Tennekes vortex rotation period and core-boundary circulation -/

/-- Period $T = \frac{2\pi}{\omega}$ of vortex core rotation at angular frequency $\omega$. -/
noncomputable def vortexRotationPeriod (ω : ℝ) : ℝ :=
  2 * Real.pi / ω

/-- Unfolding lemma for `vortexRotationPeriod`. -/
theorem vortexRotationPeriod_def (ω : ℝ) :
    vortexRotationPeriod ω = 2 * Real.pi / ω := by
  rfl

@[simp]
theorem vortexRotationPeriod_zero : vortexRotationPeriod 0 = 0 := by
  rw [vortexRotationPeriod_def]
  simp

/-- Positivity of the vortex rotation period $T > 0$ for $\omega > 0$. -/
theorem vortexRotationPeriod_pos {ω : ℝ} (hω : 0 < ω) : 0 < vortexRotationPeriod ω := by
  rw [vortexRotationPeriod_def]
  exact div_pos Real.two_pi_pos hω

/-- Circulation $\Gamma = 2\pi \mathsf{a} v_a$ around a circular vortex core of radius $\mathsf{a}$
with fluid speed $v_a$ on the core boundary. -/
noncomputable def coreBoundaryCirculation (a v_a : ℝ) : ℝ :=
  2 * Real.pi * a * v_a

/-- Unfolding lemma for `coreBoundaryCirculation`. -/
theorem coreBoundaryCirculation_def (a v_a : ℝ) :
    coreBoundaryCirculation a v_a = 2 * Real.pi * a * v_a := by
  rfl

@[simp]
theorem coreBoundaryCirculation_zero_left (v_a : ℝ) :
    coreBoundaryCirculation 0 v_a = 0 := by
  rw [coreBoundaryCirculation_def]
  simp

@[simp]
theorem coreBoundaryCirculation_zero_right (a : ℝ) :
    coreBoundaryCirculation a 0 = 0 := by
  rw [coreBoundaryCirculation_def]
  simp

/-- Positivity of `coreBoundaryCirculation` for $\mathsf{a} > 0$ and $v_a > 0$. -/
theorem coreBoundaryCirculation_pos {a v_a : ℝ} (ha : 0 < a) (hv : 0 < v_a) :
    0 < coreBoundaryCirculation a v_a := by
  rw [coreBoundaryCirculation_def]
  exact mul_pos (mul_pos Real.two_pi_pos ha) hv

/-- Core circulation $\Gamma = 2\pi \mathsf{a}^2 \omega$ expressed in terms of core radius
$\mathsf{a}$ and rotation frequency $\omega$. -/
noncomputable def coreRotationCirculation (a ω : ℝ) : ℝ :=
  2 * Real.pi * a ^ 2 * ω

/-- Unfolding lemma for `coreRotationCirculation`. -/
theorem coreRotationCirculation_def (a ω : ℝ) :
    coreRotationCirculation a ω = 2 * Real.pi * a ^ 2 * ω := by
  rfl

@[simp]
theorem coreRotationCirculation_zero_left (ω : ℝ) :
    coreRotationCirculation 0 ω = 0 := by
  rw [coreRotationCirculation_def]
  simp

@[simp]
theorem coreRotationCirculation_zero_right (a : ℝ) :
    coreRotationCirculation a 0 = 0 := by
  rw [coreRotationCirculation_def]
  simp

/-- Rigid-rotation boundary velocity relation $v_a = \mathsf{a} \omega$ identifies
`coreBoundaryCirculation a (a * ω)` with `coreRotationCirculation a ω`. -/
@[simp]
theorem coreBoundaryCirculation_mul_eq_coreRotationCirculation (a ω : ℝ) :
    coreBoundaryCirculation a (a * ω) = coreRotationCirculation a ω := by
  rw [coreBoundaryCirculation_def, coreRotationCirculation_def]
  ring

/-- Positivity of `coreRotationCirculation` for $\mathsf{a} \neq 0$ and $\omega > 0$. -/
theorem coreRotationCirculation_pos {a ω : ℝ} (ha : a ≠ 0) (hω : 0 < ω) :
    0 < coreRotationCirculation a ω := by
  rw [coreRotationCirculation_def]
  exact mul_pos (mul_pos Real.two_pi_pos (sq_pos_of_ne_zero ha)) hω

/-- Vortex rotation period $\mathsf{t^v} = T = \frac{4\pi^2 \mathsf{a}^2}{\Gamma}$ for core
radius $\mathsf{a}$ and circulation $\Gamma$. -/
noncomputable def rotationLifetime (a Γ : ℝ) : ℝ :=
  4 * Real.pi ^ 2 * a ^ 2 / Γ

/-- Unfolding lemma for `rotationLifetime`. -/
theorem rotationLifetime_def (a Γ : ℝ) :
    rotationLifetime a Γ = 4 * Real.pi ^ 2 * a ^ 2 / Γ := by
  rfl

@[simp]
theorem rotationLifetime_zero_radius (Γ : ℝ) : rotationLifetime 0 Γ = 0 := by
  rw [rotationLifetime_def]
  simp

@[simp]
theorem rotationLifetime_zero_circ (a : ℝ) : rotationLifetime a 0 = 0 := by
  rw [rotationLifetime_def]
  simp

/-- Positivity of `rotationLifetime` for $\mathsf{a} \neq 0$ and $\Gamma > 0$. -/
theorem rotationLifetime_pos {a Γ : ℝ} (ha : a ≠ 0) (hΓ : 0 < Γ) :
    0 < rotationLifetime a Γ := by
  rw [rotationLifetime_def]
  exact div_pos
    (mul_pos (mul_pos (by norm_num) (sq_pos_of_pos Real.pi_pos)) (sq_pos_of_ne_zero ha)) hΓ

/-- Tennekes identity $\frac{2\pi}{\omega} = \frac{4\pi^2 \mathsf{a}^2}{2\pi \mathsf{a}^2 \omega}$
identifying `vortexRotationPeriod ω` with `rotationLifetime a (coreRotationCirculation a ω)` for
$\mathsf{a} \neq 0$ and $\omega \neq 0$. -/
theorem vortexRotationPeriod_eq_rotationLifetime {a ω : ℝ} (ha : a ≠ 0) (hω : ω ≠ 0) :
    vortexRotationPeriod ω = rotationLifetime a (coreRotationCirculation a ω) := by
  rw [vortexRotationPeriod_def, rotationLifetime_def, coreRotationCirculation_def]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  norm_num

/-! ### Saffman vortex core radius, rotation lifetime maximum, and energy-time cutoff -/

/-- Saffman thin-core vortex radius
$\mathsf{a} = 8 R \exp\bigl(-\frac{4\pi\beta_1 R^2}{t_0 \Gamma}\bigr)$
determined by matching the Saffman vortex ring speed to $\beta_1 R / t_0$. -/
noncomputable def saffmanCoreRadius (β₁ t₀ R Γ : ℝ) : ℝ :=
  8 * R * Real.exp (-(4 * Real.pi * β₁ * R ^ 2) / (t₀ * Γ))

/-- Unfolding lemma for `saffmanCoreRadius`. -/
theorem saffmanCoreRadius_def (β₁ t₀ R Γ : ℝ) :
    saffmanCoreRadius β₁ t₀ R Γ =
      8 * R * Real.exp (-(4 * Real.pi * β₁ * R ^ 2) / (t₀ * Γ)) := by
  rfl

@[simp]
theorem saffmanCoreRadius_zero_radius (β₁ t₀ Γ : ℝ) :
    saffmanCoreRadius β₁ t₀ 0 Γ = 0 := by
  rw [saffmanCoreRadius_def]
  simp

/-- For $R > 0$, the Saffman vortex core radius is strictly positive. -/
theorem saffmanCoreRadius_pos {β₁ t₀ R Γ : ℝ} (hR : 0 < R) :
    0 < saffmanCoreRadius β₁ t₀ R Γ := by
  rw [saffmanCoreRadius_def]
  exact mul_pos (mul_pos (by norm_num) hR) (Real.exp_pos _)

/-- Consistency with Saffman's velocity relation: for $t_0 > 0$, $R > 0$, and $\Gamma > 0$,
$\frac{\Gamma}{4\pi R} \ln \frac{8R}{\mathsf{a}} = \frac{\beta_1 R}{t_0}$. -/
theorem saffmanVelocity_eq_ringSpeed (β₁ : ℝ) {t₀ R Γ : ℝ}
    (ht₀ : 0 < t₀) (hR : 0 < R) (hΓ : 0 < Γ) :
    (Γ / (4 * Real.pi * R)) * Real.log ((8 * R) / saffmanCoreRadius β₁ t₀ R Γ) =
      β₁ * R / t₀ := by
  rw [saffmanCoreRadius_def]
  have h8R : 8 * R ≠ 0 := mul_ne_zero (by norm_num) hR.ne'
  have hdiv : (8 * R) / (8 * R * Real.exp (-(4 * Real.pi * β₁ * R ^ 2) / (t₀ * Γ))) =
      Real.exp ((4 * Real.pi * β₁ * R ^ 2) / (t₀ * Γ)) := by
    rw [div_mul_eq_div_div, div_self h8R, one_div, ← Real.exp_neg, neg_div, neg_neg]
  rw [hdiv, Real.log_exp]
  have hpiR : 4 * Real.pi * R ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hR.ne'
  have htG : t₀ * Γ ≠ 0 := mul_ne_zero ht₀.ne' hΓ.ne'
  have hD : (4 * Real.pi * R) * (t₀ * Γ) ≠ 0 := mul_ne_zero hpiR htG
  apply mul_right_cancel₀ hD
  have h1 : (Γ / (4 * Real.pi * R)) * (4 * Real.pi * R) = Γ := div_mul_cancel₀ Γ hpiR
  have h2 : (4 * Real.pi * β₁ * R ^ 2 / (t₀ * Γ)) * (t₀ * Γ) = 4 * Real.pi * β₁ * R ^ 2 :=
    div_mul_cancel₀ _ htG
  have h3 : (β₁ * R / t₀) * t₀ = β₁ * R := div_mul_cancel₀ _ ht₀.ne'
  calc
    (Γ / (4 * Real.pi * R)) * (4 * Real.pi * β₁ * R ^ 2 / (t₀ * Γ)) *
        ((4 * Real.pi * R) * (t₀ * Γ))
      = ((Γ / (4 * Real.pi * R)) * (4 * Real.pi * R)) *
          ((4 * Real.pi * β₁ * R ^ 2 / (t₀ * Γ)) * (t₀ * Γ)) := by ring
    _ = Γ * (4 * Real.pi * β₁ * R ^ 2) := by rw [h1, h2]
    _ = ((β₁ * R / t₀) * t₀) * (4 * Real.pi * R * Γ) := by rw [h3]; ring
    _ = (β₁ * R / t₀) * ((4 * Real.pi * R) * (t₀ * Γ)) := by ring

/-- Geometric scale parameter $\eta = \frac{8\pi R^2}{\Gamma}$ for ring radius $R$ and
circulation $\Gamma$. -/
noncomputable def lifetimeScaleParam (R Γ : ℝ) : ℝ :=
  8 * Real.pi * R ^ 2 / Γ

/-- Unfolding lemma for `lifetimeScaleParam`. -/
theorem lifetimeScaleParam_def (R Γ : ℝ) :
    lifetimeScaleParam R Γ = 8 * Real.pi * R ^ 2 / Γ := by
  rfl

@[simp]
theorem lifetimeScaleParam_zero_radius (Γ : ℝ) : lifetimeScaleParam 0 Γ = 0 := by
  rw [lifetimeScaleParam_def]
  simp

@[simp]
theorem lifetimeScaleParam_zero_circ (R : ℝ) : lifetimeScaleParam R 0 = 0 := by
  rw [lifetimeScaleParam_def]
  simp

/-- Vortex lifetime function $F(\eta) = 32\pi \eta \exp\bigl(-\frac{\beta_1 \eta}{t_0}\bigr)$
in terms of the scale parameter $\eta = \frac{8\pi R^2}{\Gamma}$. -/
noncomputable def lifetimeOfScale (β₁ t₀ η : ℝ) : ℝ :=
  32 * Real.pi * η * Real.exp (-(β₁ * η) / t₀)

/-- Unfolding lemma for `lifetimeOfScale`. -/
theorem lifetimeOfScale_def (β₁ t₀ η : ℝ) :
    lifetimeOfScale β₁ t₀ η = 32 * Real.pi * η * Real.exp (-(β₁ * η) / t₀) := by
  rfl

@[simp]
theorem lifetimeOfScale_zero_scale (β₁ t₀ : ℝ) : lifetimeOfScale β₁ t₀ 0 = 0 := by
  rw [lifetimeOfScale_def]
  simp

/-- Substituting the Saffman core radius $\mathsf{a}$ into the rotation period yields
$\mathsf{t^v} = F(\eta)$ with $\eta = \frac{8\pi R^2}{\Gamma}$ for $t_0 \neq 0$ and
$\Gamma \neq 0$. -/
theorem rotationLifetime_saffmanCoreRadius_eq
    (β₁ : ℝ) {t₀ : ℝ} (ht₀ : t₀ ≠ 0) (R : ℝ) {Γ : ℝ} (hΓ : Γ ≠ 0) :
    rotationLifetime (saffmanCoreRadius β₁ t₀ R Γ) Γ =
      lifetimeOfScale β₁ t₀ (lifetimeScaleParam R Γ) := by
  rw [rotationLifetime_def, saffmanCoreRadius_def, lifetimeOfScale_def, lifetimeScaleParam_def]
  have hexp :
      (2 : ℕ) * (-(4 * Real.pi * β₁ * R ^ 2) / (t₀ * Γ)) =
        -(β₁ * (8 * Real.pi * R ^ 2 / Γ)) / t₀ := by
    rw [← mul_div_assoc, div_eq_div_iff (mul_ne_zero ht₀ hΓ) ht₀]
    calc
      ((2 : ℕ) : ℝ) * -(4 * Real.pi * β₁ * R ^ 2) * t₀
        = -(β₁ * t₀ * (8 * Real.pi * R ^ 2)) := by ring
      _ = -(β₁ * t₀ * ((8 * Real.pi * R ^ 2 / Γ) * Γ)) := by rw [div_mul_cancel₀ _ hΓ]
      _ = -(β₁ * (8 * Real.pi * R ^ 2 / Γ)) * (t₀ * Γ) := by ring
  rw [mul_pow, ← Real.exp_nat_mul, hexp]
  apply mul_right_cancel₀ hΓ
  have hL :
      4 * Real.pi ^ 2 * ((8 * R) ^ 2 * Real.exp (-(β₁ * (8 * Real.pi * R ^ 2 / Γ)) / t₀)) /
          Γ * Γ =
        4 * Real.pi ^ 2 * ((8 * R) ^ 2 * Real.exp (-(β₁ * (8 * Real.pi * R ^ 2 / Γ)) / t₀)) :=
    div_mul_cancel₀ _ hΓ
  have hR : (8 * Real.pi * R ^ 2 / Γ) * Γ = 8 * Real.pi * R ^ 2 := div_mul_cancel₀ _ hΓ
  calc
    4 * Real.pi ^ 2 * ((8 * R) ^ 2 * Real.exp (-(β₁ * (8 * Real.pi * R ^ 2 / Γ)) / t₀)) /
        Γ * Γ
      = 4 * Real.pi ^ 2 *
          ((8 * R) ^ 2 * Real.exp (-(β₁ * (8 * Real.pi * R ^ 2 / Γ)) / t₀)) := hL
    _ = 32 * Real.pi * (8 * Real.pi * R ^ 2) *
          Real.exp (-(β₁ * (8 * Real.pi * R ^ 2 / Γ)) / t₀) := by ring
    _ = 32 * Real.pi * ((8 * Real.pi * R ^ 2 / Γ) * Γ) *
          Real.exp (-(β₁ * (8 * Real.pi * R ^ 2 / Γ)) / t₀) := by rw [hR]
    _ = 32 * Real.pi * (8 * Real.pi * R ^ 2 / Γ) *
          Real.exp (-(β₁ * (8 * Real.pi * R ^ 2 / Γ)) / t₀) * Γ := by ring

/-- Maximum vortex lifetime $\mathsf{t^v}_{\max} = \frac{32\pi t_0}{\beta_1 e}$ attained at
$\eta = t_0 / \beta_1$. -/
noncomputable def maxVortexLifetime (β₁ t₀ : ℝ) : ℝ :=
  32 * Real.pi * t₀ / (β₁ * Real.exp 1)

/-- Unfolding lemma for `maxVortexLifetime`. -/
theorem maxVortexLifetime_def (β₁ t₀ : ℝ) :
    maxVortexLifetime β₁ t₀ = 32 * Real.pi * t₀ / (β₁ * Real.exp 1) := by
  rfl

@[simp]
theorem maxVortexLifetime_zero_time (β₁ : ℝ) : maxVortexLifetime β₁ 0 = 0 := by
  rw [maxVortexLifetime_def]
  simp

@[simp]
theorem maxVortexLifetime_zero_beta (t₀ : ℝ) : maxVortexLifetime 0 t₀ = 0 := by
  rw [maxVortexLifetime_def]
  simp

/-- When $\beta_1 > 0$ and $t_0 > 0$, the maximal vortex lifetime $\mathsf{t^v}_{\max}$ is
strictly positive. -/
theorem maxVortexLifetime_pos {β₁ t₀ : ℝ} (hβ : 0 < β₁) (ht₀ : 0 < t₀) :
    0 < maxVortexLifetime β₁ t₀ := by
  rw [maxVortexLifetime_def]
  exact div_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) ht₀) (mul_pos hβ (Real.exp_pos 1))

/-- Evaluating $F(\eta)$ at $\eta = t_0 / \beta_1$ (for $\beta_1 \neq 0$) yields
$\mathsf{t^v}_{\max}$. -/
theorem lifetimeOfScale_at_opt {β₁ : ℝ} (hβ : β₁ ≠ 0) (t₀ : ℝ) :
    lifetimeOfScale β₁ t₀ (t₀ / β₁) = maxVortexLifetime β₁ t₀ := by
  by_cases ht₀ : t₀ = 0
  · subst ht₀
    simp
  · rw [lifetimeOfScale_def, maxVortexLifetime_def, mul_div_cancel₀ t₀ hβ]
    have hdiv : -t₀ / t₀ = -1 := by rw [neg_div, div_self ht₀]
    rw [hdiv, Real.exp_neg, eq_div_iff (mul_ne_zero hβ (Real.exp_pos 1).ne')]
    calc
      32 * Real.pi * (t₀ / β₁) * (Real.exp 1)⁻¹ * (β₁ * Real.exp 1)
        = 32 * Real.pi * ((t₀ / β₁) * β₁) * ((Real.exp 1)⁻¹ * Real.exp 1) := by ring
      _ = 32 * Real.pi * t₀ * 1 := by
        rw [div_mul_cancel₀ t₀ hβ, inv_mul_cancel₀ (Real.exp_pos 1).ne']
      _ = 32 * Real.pi * t₀ := mul_one _

private lemma exp_one_mul_eq_exp_iff (x : ℝ) : Real.exp 1 * x = Real.exp x ↔ x = 1 := by
  constructor
  · intro h
    by_contra hx1
    rcases le_or_gt x 0 with hx0 | hx0
    · have hle : Real.exp 1 * x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos 1).le hx0
      linarith [Real.exp_pos x]
    · have hlog : Real.log x ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hx0 hx1
      have hlt : Real.log x + 1 < Real.exp (Real.log x) := Real.add_one_lt_exp hlog
      rw [Real.exp_log hx0] at hlt
      have hexp : Real.exp (Real.log x + 1) < Real.exp x := Real.exp_strictMono hlt
      rw [Real.exp_add, Real.exp_log hx0, mul_comm] at hexp
      linarith
  · rintro rfl
    exact mul_one _

private lemma lifetimeOfScale_eq_max_mul {β₁ t₀ : ℝ} (hβ : β₁ ≠ 0) (ht₀ : t₀ ≠ 0) (η : ℝ) :
    lifetimeOfScale β₁ t₀ η =
      maxVortexLifetime β₁ t₀ * (Real.exp (-(β₁ * η / t₀)) * (Real.exp 1 * (β₁ * η / t₀))) := by
  rw [lifetimeOfScale_def, maxVortexLifetime_def, neg_div]
  have h1 : (32 * Real.pi * t₀ / (β₁ * Real.exp 1)) * (Real.exp 1 * (β₁ * η / t₀)) =
      32 * Real.pi * η := by
    rw [div_mul_eq_mul_div, div_eq_iff (mul_ne_zero hβ (Real.exp_pos 1).ne')]
    calc
      (32 * Real.pi * t₀) * (Real.exp 1 * (β₁ * η / t₀))
        = 32 * Real.pi * Real.exp 1 * ((β₁ * η / t₀) * t₀) := by ring
      _ = 32 * Real.pi * Real.exp 1 * (β₁ * η) := by rw [div_mul_cancel₀ _ ht₀]
      _ = 32 * Real.pi * η * (β₁ * Real.exp 1) := by ring
  calc
    32 * Real.pi * η * Real.exp (-(β₁ * η / t₀))
      = (32 * Real.pi * t₀ / (β₁ * Real.exp 1)) * (Real.exp 1 * (β₁ * η / t₀)) *
          Real.exp (-(β₁ * η / t₀)) := by rw [h1]
    _ = (32 * Real.pi * t₀ / (β₁ * Real.exp 1)) *
          (Real.exp (-(β₁ * η / t₀)) * (Real.exp 1 * (β₁ * η / t₀))) := by ring

/-- Global maximum bound: for $\beta_1 > 0$ and $t_0 > 0$, $F(\eta) \le \mathsf{t^v}_{\max}$
for every $\eta \in \mathbb{R}$. -/
theorem lifetimeOfScale_le_max {β₁ t₀ : ℝ} (hβ : 0 < β₁) (ht₀ : 0 < t₀) (η : ℝ) :
    lifetimeOfScale β₁ t₀ η ≤ maxVortexLifetime β₁ t₀ := by
  rw [lifetimeOfScale_eq_max_mul hβ.ne' ht₀.ne' η]
  have hM : 0 < maxVortexLifetime β₁ t₀ := maxVortexLifetime_pos hβ ht₀
  set x := β₁ * η / t₀
  have hexp : Real.exp (-x) * (Real.exp 1 * x) ≤ 1 := by
    calc
      Real.exp (-x) * (Real.exp 1 * x)
        ≤ Real.exp (-x) * Real.exp x :=
          mul_le_mul_of_nonneg_left Real.exp_one_mul_le_exp (Real.exp_pos (-x)).le
      _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  calc
    maxVortexLifetime β₁ t₀ * (Real.exp (-x) * (Real.exp 1 * x))
      ≤ maxVortexLifetime β₁ t₀ * 1 := mul_le_mul_of_nonneg_left hexp hM.le
    _ = maxVortexLifetime β₁ t₀ := mul_one _

/-- Uniqueness of the maximizer: for $\beta_1 > 0$ and $t_0 > 0$,
$F(\eta) = \mathsf{t^v}_{\max}$ if and only if $\eta = t_0 / \beta_1$. -/
theorem lifetimeOfScale_eq_max_iff {β₁ t₀ : ℝ} (hβ : 0 < β₁) (ht₀ : 0 < t₀) (η : ℝ) :
    lifetimeOfScale β₁ t₀ η = maxVortexLifetime β₁ t₀ ↔ η = t₀ / β₁ := by
  rw [lifetimeOfScale_eq_max_mul hβ.ne' ht₀.ne' η]
  have hM : 0 < maxVortexLifetime β₁ t₀ := maxVortexLifetime_pos hβ ht₀
  set x := β₁ * η / t₀
  have h1 : Real.exp (-x) * Real.exp x = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  calc
    maxVortexLifetime β₁ t₀ * (Real.exp (-x) * (Real.exp 1 * x)) = maxVortexLifetime β₁ t₀
      ↔ maxVortexLifetime β₁ t₀ * (Real.exp (-x) * (Real.exp 1 * x)) =
          maxVortexLifetime β₁ t₀ * 1 := by rw [mul_one]
    _ ↔ Real.exp (-x) * (Real.exp 1 * x) = 1 := mul_left_cancel_iff_of_pos hM
    _ ↔ Real.exp (-x) * (Real.exp 1 * x) = Real.exp (-x) * Real.exp x := by rw [h1]
    _ ↔ Real.exp 1 * x = Real.exp x := mul_left_cancel_iff_of_pos (Real.exp_pos (-x))
    _ ↔ x = 1 := exp_one_mul_eq_exp_iff x
    _ ↔ η = t₀ / β₁ := by
      rw [div_eq_iff ht₀.ne', one_mul, mul_comm, eq_div_iff hβ.ne']

/-- Upper cutoff $\Delta\mathsf{t}$ for the vortex-lifetime integral, equal to
$\mathsf{t^v}_{\max}$ when $\hbar / \delta\mathcal{E}_f < \mathsf{t^v}_{\max}$ and
$\hbar / \delta\mathcal{E}_f$ otherwise. -/
noncomputable def lifetimeUpperCutoff (tvMax ℏ δE : ℝ) : ℝ :=
  if ℏ / δE < tvMax then tvMax else ℏ / δE

/-- Unfolding lemma for `lifetimeUpperCutoff`. -/
theorem lifetimeUpperCutoff_def (tvMax ℏ δE : ℝ) :
    lifetimeUpperCutoff tvMax ℏ δE = if ℏ / δE < tvMax then tvMax else ℏ / δE := by
  rfl

@[simp]
theorem lifetimeUpperCutoff_of_lt {tvMax ℏ δE : ℝ} (h : ℏ / δE < tvMax) :
    lifetimeUpperCutoff tvMax ℏ δE = tvMax := by
  rw [lifetimeUpperCutoff_def]
  exact ite_eq_left_iff.mpr fun h' ↦ (h' h).elim

@[simp]
theorem lifetimeUpperCutoff_of_le {tvMax ℏ δE : ℝ} (h : tvMax ≤ ℏ / δE) :
    lifetimeUpperCutoff tvMax ℏ δE = ℏ / δE := by
  rw [lifetimeUpperCutoff_def]
  exact ite_eq_right_iff.mpr fun h' ↦ (not_lt.2 h h').elim

/-- Expression of the lifetime integration cutoff as
$\Delta\mathsf{t} = \max(\mathsf{t^v}_{\max}, \hbar / \delta\mathcal{E}_f)$. -/
theorem lifetimeUpperCutoff_eq_max (tvMax ℏ δE : ℝ) :
    lifetimeUpperCutoff tvMax ℏ δE = max tvMax (ℏ / δE) := by
  by_cases h : ℏ / δE < tvMax
  · rw [lifetimeUpperCutoff_of_lt h, max_eq_left h.le]
  · rw [lifetimeUpperCutoff_of_le (le_of_not_gt h), max_eq_right (le_of_not_gt h)]

/-- When $\mathsf{t^v}_{\max} > 0$, the lifetime integration cutoff $\Delta\mathsf{t}$ is
strictly positive. -/
theorem lifetimeUpperCutoff_pos {tvMax : ℝ} (htv : 0 < tvMax) (ℏ δE : ℝ) :
    0 < lifetimeUpperCutoff tvMax ℏ δE := by
  rw [lifetimeUpperCutoff_eq_max]
  exact lt_of_lt_of_le htv (le_max_left _ _)

end Papers.arxiv_2303_05908

end
