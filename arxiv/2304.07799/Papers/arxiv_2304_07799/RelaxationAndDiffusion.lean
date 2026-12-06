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

public import Papers.arxiv_2304_07799.EntropyDissipation
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pressure-Equilibrium Relaxation ODEs and Analytical Diffusion Profile

Formalizes the fractional-step thermal relaxation reduction, exact linearized temperature-relaxation
ODE solution, pressure-equilibrium mass-diffusion volume-fraction rate, and exact 1D
error-function binary diffusion profile in Sections 3 and 4.1 of Chao Zhang and Lifeng Wang,
*On the computation of thermo-relaxing multi-component flows with the Baer-Nunziato model*,
`arXiv:2304.07799v1`.

## Main declarations

- `Papers.arxiv_2304_07799.pressureEquilCoeff`,
  `Papers.arxiv_2304_07799.effectiveThermalRelaxRate`: pressure-equilibrium volume-fraction
  coefficient $\Lambda$ (`eq:kappa`) and effective thermal relaxation rate $\widehat{\eta}_k$
  (`eq:dTkdt`).
- `Papers.arxiv_2304_07799.thermalRelax_pressureEquil_coeff`,
  `Papers.arxiv_2304_07799.thermalRelax_pressureEquil_coeff_forward`,
  `Papers.arxiv_2304_07799.thermalRelax_temp_rate`: exact derivation of $\Lambda$ and
  $\mathrm{d}T_k / \mathrm{d}t = \widehat{\eta}_k (T_{k^*} - T_k)$ under instantaneous pressure
  equilibrium $\partial_t p_0 = \partial_t p_1$.
- `Papers.arxiv_2304_07799.thermalRelaxTemp1`,
  `Papers.arxiv_2304_07799.thermalRelaxTemp2`: exact analytical solution of the linearized
  two-temperature relaxation ODE system (`apssamp.tex`, lines 542–557), together with initial
  conditions, conservation invariant, exponential decay, and asymptotic equilibrium limit.
- `Papers.arxiv_2304_07799.massDiffusionVolFracRate`,
  `Papers.arxiv_2304_07799.massDiffusionVolFracRate_eq`: pressure-equilibrium volume-fraction
  rate during mass diffusion (`apssamp.tex`, eq. `eq:dalpdt_md`), with non-vacuity witnesses.
- `Papers.arxiv_2304_07799.erfDiffusionDensity`,
  `Papers.arxiv_2304_07799.erfDiffusionDensity_pos`,
  `Papers.arxiv_2304_07799.erfDiffusionDensity_heat_eq`,
  `Papers.arxiv_2304_07799.erfDiffusionDensity_continuity_eq`: exact 1D binary diffusion
  profile (`apssamp.tex`, eq. `eq:pure_diff_rho`, lines 597–608) solving the diffusion and
  mass-continuity PDEs.

## Source correspondence

- Section 3.1 (`apssamp.tex`, eqs. `eq:sub_relax`, `eq:sub_relax_alpk`, `eq:kappa`, `eq:dTkdt`,
  lines 511–537): pressure-equilibrium thermal relaxation rate reduction.
- Section 3.1 (`apssamp.tex`, lines 540–557): analytical solution of the linearized relaxation
  ODE system.
- Section 3.2 (`apssamp.tex`, eq. `eq:dalpdt_md`, lines 564–578): pressure-equilibrium volume
  fraction evolution during mass diffusion.
- Section 4.1 (`apssamp.tex`, eq. `eq:pure_diff_rho`, lines 597–608): exact 1D error-function
  density profile and mass-weighted diffusion velocity.

## Formalization Notes

- Section 3.1 (`apssamp.tex`, eqs. `eq:sub_relax_alpk`–`eq:kappa`, lines 518–528): uniqueness of
  $\Lambda$ in `thermalRelax_pressureEquil_coeff` requires non-equilibrium thermal relaxation
  `hQ : thermalRelaxation η T 0 ≠ 0` (at equilibrium $\mathcal{Q}_0 = 0$, every $\Lambda \in
  \mathbb{R}$ satisfies the pressure-equilibrium system, proved in
  `thermalRelax_pressureEquil_at_equil_arbitrary`). Conversely, `Λ = pressureEquilCoeff α p γ`
  enforces $\partial_t p_0 = \partial_t p_1$ unconditionally without `hQ`
  (`thermalRelax_pressureEquil_coeff_forward`).
- Section 3.2 (`apssamp.tex`, line 568 vs. eq. `eq:dalpdt_md` at line 576): line 568 writes
  $\partial_t(\alpha_k \rho_k e_k) = \mathcal{E}_k - p_I \partial_t \alpha_k$ while omitting the
  advective mass-flux term $e_k \mathcal{C}_k$ from $-\nabla \cdot (\alpha_k \rho_k e_k
  \mathbf{w}_k) = -\alpha_k \rho_k \mathbf{w}_k \cdot \nabla e_k + e_k \mathcal{C}_k$, whereas
  eq. `eq:dalpdt_md` follows from the non-conservative internal-energy form
  $\alpha_k \rho_k \partial_t e_k = \mathcal{E}_k - p_I \partial_t \alpha_k$. Both the positive
  derivation (`massDiffusionVolFracRate_eq`), a counterexample for the conservative writing
  (`massDiffusionVolFracRate_conservative_counterexample`), and their existential non-vacuity
  witnesses are formalized below.
-/

public section

namespace Papers.arxiv_2304_07799

noncomputable section

open Filter Topology

/-! ### 1. Pressure-Equilibrium Thermal Relaxation Rate Reduction -/

/-- Pressure-equilibrium volume-fraction coefficient
$$\Lambda = \frac{1}{p_I + \frac{p_0 / \alpha_0 + p_1 / \alpha_1}
{(\gamma_0 - 1) / \alpha_0 + (\gamma_1 - 1) / \alpha_1}}.$$ -/
@[nolint defsWithUnderscore]
def pressureEquilCoeff (α p γ : Fin 2 → ℝ) : ℝ :=
  1 / (interfacialPressure α p +
    (p 0 / α 0 + p 1 / α 1) / ((γ 0 - 1) / α 0 + (γ 1 - 1) / α 1))

theorem pressureEquilCoeff_def (α p γ : Fin 2 → ℝ) :
    pressureEquilCoeff α p γ =
      1 / (interfacialPressure α p +
        (p 0 / α 0 + p 1 / α 1) / ((γ 0 - 1) / α 0 + (γ 1 - 1) / α 1)) := by rfl

/-- Effective thermal relaxation rate $\widehat{\eta}_k$. -/
@[nolint defsWithUnderscore]
def effectiveThermalRelaxRate (α p γ m Cv : Fin 2 → ℝ) (η : ℝ) (k : Fin 2) : ℝ :=
  (((p 0 / α 0 + p 1 / α 1) / ((γ 0 - 1) / α 0 + (γ 1 - 1) / α 1)) /
    (((p 0 / α 0 + p 1 / α 1) / ((γ 0 - 1) / α 0 + (γ 1 - 1) / α 1) +
      interfacialPressure α p) * m k * Cv k)) * η

theorem effectiveThermalRelaxRate_def (α p γ m Cv : Fin 2 → ℝ) (η : ℝ) (k : Fin 2) :
    effectiveThermalRelaxRate α p γ m Cv η k =
      (((p 0 / α 0 + p 1 / α 1) / ((γ 0 - 1) / α 0 + (γ 1 - 1) / α 1)) /
        (((p 0 / α 0 + p 1 / α 1) / ((γ 0 - 1) / α 0 + (γ 1 - 1) / α 1) +
          interfacialPressure α p) * m k * Cv k)) * η := by rfl

/-- Positivity of `pressureEquilCoeff` when $\alpha_k > 0$, $\gamma_k > 1$, and $p_k > 0$. -/
theorem pressureEquilCoeff_pos {α p γ : Fin 2 → ℝ}
    (hα : ∀ k, 0 < α k) (hγ : ∀ k, 1 < γ k) (hp : ∀ k, 0 < p k) :
    0 < pressureEquilCoeff α p γ := by
  rw [pressureEquilCoeff_def]
  have h1 := hα 0; have h2 := hα 1
  have h3 := sub_pos.mpr (hγ 0); have h4 := sub_pos.mpr (hγ 1)
  have h5 := hp 0; have h6 := hp 1
  rw [interfacialPressure_def]
  positivity

/-- Positivity of `effectiveThermalRelaxRate` when $\alpha_k > 0$, $\gamma_k > 1$, $p_k > 0$,
$m_k > 0$, $C_{vk} > 0$, and $\eta > 0$. -/
theorem effectiveThermalRelaxRate_pos {α p γ m Cv : Fin 2 → ℝ} {η : ℝ}
    (hα : ∀ k, 0 < α k) (hγ : ∀ k, 1 < γ k) (hp : ∀ k, 0 < p k)
    (hm : ∀ k, 0 < m k) (hCv : ∀ k, 0 < Cv k) (hη : 0 < η) (k : Fin 2) :
    0 < effectiveThermalRelaxRate α p γ m Cv η k := by
  rw [effectiveThermalRelaxRate_def]
  have h1 := hα 0; have h2 := hα 1
  have h3 := sub_pos.mpr (hγ 0); have h4 := sub_pos.mpr (hγ 1)
  have h5 := hp 0; have h6 := hp 1
  have h7 := hm k; have h8 := hCv k
  rw [interfacialPressure_def]
  positivity

private lemma pressureEquilCoeff_denom_pos_aux {α p γ : Fin 2 → ℝ}
    (hα : ∀ k, 0 < α k) (hγ : ∀ k, 1 < γ k) (hp : ∀ k, 0 < p k) :
    0 < (γ 0 - 1) / α 0 + (γ 1 - 1) / α 1 ∧
      0 < p 0 / α 0 + p 1 / α 1 ∧
      0 ≤ interfacialPressure α p ∧
      0 < interfacialPressure α p +
        (p 0 / α 0 + p 1 / α 1) / ((γ 0 - 1) / α 0 + (γ 1 - 1) / α 1) ∧
      (γ 0 - 1) * α 1 + α 0 * (γ 1 - 1) ≠ 0 := by
  have h1 := hα 0; have h2 := hα 1
  have h3 := sub_pos.mpr (hγ 0); have h4 := sub_pos.mpr (hγ 1)
  have h5 := hp 0; have h6 := hp 1
  have hSumγ : 0 < (γ 0 - 1) / α 0 + (γ 1 - 1) / α 1 := by positivity
  have hSump : 0 < p 0 / α 0 + p 1 / α 1 := by positivity
  have hpI : 0 ≤ interfacialPressure α p := by
    rw [interfacialPressure_def]
    positivity
  have hdenom : 0 < interfacialPressure α p +
      (p 0 / α 0 + p 1 / α 1) / ((γ 0 - 1) / α 0 + (γ 1 - 1) / α 1) := by positivity
  have hSumγ2 : (γ 0 - 1) * α 1 + α 0 * (γ 1 - 1) ≠ 0 := by positivity
  exact ⟨hSumγ, hSump, hpI, hdenom, hSumγ2⟩

/-- Exact derivation of the pressure-equilibrium coefficient $\Lambda$ from instantaneous
pressure equilibrium $\partial_t p_0 = \partial_t p_1$ under nontrivial thermal relaxation
$\mathcal{Q}_0 \ne 0$. -/
theorem thermalRelax_pressureEquil_coeff {α p γ T dαdt dpdt dE_dt : Fin 2 → ℝ} {η Λ : ℝ}
    (hα : ∀ k, 0 < α k) (hγ : ∀ k, 1 < γ k) (hp : ∀ k, 0 < p k)
    (hQ : thermalRelaxation η T 0 ≠ 0)
    (hEOS : ∀ k, dαdt k * p k + α k * dpdt k = (γ k - 1) * dE_dt k)
    (hdα : ∀ k, dαdt k = Λ * thermalRelaxation η T k)
    (hdE : ∀ k, dE_dt k = thermalRelaxation η T k - interfacialPressure α p * dαdt k)
    (hpeq : dpdt 0 = dpdt 1) :
    Λ = pressureEquilCoeff α p γ := by
  have hQ1 : thermalRelaxation η T 1 = -thermalRelaxation η T 0 := by
    linarith [thermalRelaxation_zero_add_one η T]
  have h0 := hEOS 0
  have h1 := hEOS 1
  rw [hdE 0, hdα 0] at h0
  rw [hdE 1, hdα 1, hQ1] at h1
  have hα0 : α 0 ≠ 0 := (hα 0).ne'
  have hα1 : α 1 ≠ 0 := (hα 1).ne'
  have hdp0 : dpdt 0 =
      ((γ 0 - 1) * (1 - interfacialPressure α p * Λ) - p 0 * Λ) / α 0 *
        thermalRelaxation η T 0 := by
    field_simp [hα0]
    linarith
  have hdp1 : dpdt 1 =
      -(((γ 1 - 1) * (1 - interfacialPressure α p * Λ) - p 1 * Λ) / α 1) *
        thermalRelaxation η T 0 := by
    field_simp [hα1]
    linarith
  rw [hdp0, hdp1] at hpeq
  have hratio : ((γ 0 - 1) * (1 - interfacialPressure α p * Λ) - p 0 * Λ) / α 0 =
      -(((γ 1 - 1) * (1 - interfacialPressure α p * Λ) - p 1 * Λ) / α 1) :=
    mul_right_cancel₀ hQ hpeq
  have hlin : (1 - interfacialPressure α p * Λ) * ((γ 0 - 1) / α 0 + (γ 1 - 1) / α 1) =
      Λ * (p 0 / α 0 + p 1 / α 1) := by
    calc
      (1 - interfacialPressure α p * Λ) * ((γ 0 - 1) / α 0 + (γ 1 - 1) / α 1)
        = (((γ 0 - 1) * (1 - interfacialPressure α p * Λ) - p 0 * Λ) / α 0 +
            ((γ 1 - 1) * (1 - interfacialPressure α p * Λ) - p 1 * Λ) / α 1) +
            Λ * (p 0 / α 0 + p 1 / α 1) := by
          field_simp [hα0, hα1]
          ring
      _ = Λ * (p 0 / α 0 + p 1 / α 1) := by rw [hratio]; ring
  obtain ⟨hSumγ_pos, _, _, hdenom_pos, hSumγ2⟩ := pressureEquilCoeff_denom_pos_aux hα hγ hp
  rw [pressureEquilCoeff_def, eq_div_iff hdenom_pos.ne']
  field_simp [hSumγ_pos.ne', hSumγ2] at hlin ⊢
  linarith

/-- Forward pressure-equilibrium verification: setting $\Lambda = \mathrm{pressureEquilCoeff}$
unconditionally enforces $\partial_t p_0 = \partial_t p_1$ without requiring $\mathcal{Q}_0 \ne 0$.
-/
theorem thermalRelax_pressureEquil_coeff_forward {α p γ T dαdt dpdt dE_dt : Fin 2 → ℝ} {η : ℝ}
    (hα : ∀ k, 0 < α k) (hγ : ∀ k, 1 < γ k) (hp : ∀ k, 0 < p k)
    (hEOS : ∀ k, dαdt k * p k + α k * dpdt k = (γ k - 1) * dE_dt k)
    (hdα : ∀ k, dαdt k = pressureEquilCoeff α p γ * thermalRelaxation η T k)
    (hdE : ∀ k, dE_dt k = thermalRelaxation η T k - interfacialPressure α p * dαdt k) :
    dpdt 0 = dpdt 1 := by
  have hQ1 : thermalRelaxation η T 1 = -thermalRelaxation η T 0 := by
    linarith [thermalRelaxation_zero_add_one η T]
  have h0 := hEOS 0
  have h1 := hEOS 1
  rw [hdE 0, hdα 0] at h0
  rw [hdE 1, hdα 1, hQ1] at h1
  have hα0 : α 0 ≠ 0 := (hα 0).ne'
  have hα1 : α 1 ≠ 0 := (hα 1).ne'
  obtain ⟨hSumγ_pos, _, _, hdenom_pos, _⟩ := pressureEquilCoeff_denom_pos_aux hα hγ hp
  set Λ := pressureEquilCoeff α p γ
  set R := (p 0 / α 0 + p 1 / α 1) / ((γ 0 - 1) / α 0 + (γ 1 - 1) / α 1)
  have hR : R * ((γ 0 - 1) / α 0 + (γ 1 - 1) / α 1) = p 0 / α 0 + p 1 / α 1 :=
    div_mul_cancel₀ _ hSumγ_pos.ne'
  have hLam : Λ * (interfacialPressure α p + R) = 1 := by
    rw [show Λ = 1 / (interfacialPressure α p + R) from pressureEquilCoeff_def α p γ]
    exact one_div_mul_cancel hdenom_pos.ne'
  have hcancel :
      ((γ 0 - 1) * (1 - interfacialPressure α p * Λ) - p 0 * Λ) / α 0 +
        ((γ 1 - 1) * (1 - interfacialPressure α p * Λ) - p 1 * Λ) / α 1 = 0 := by
    have h1m : 1 - interfacialPressure α p * Λ = R * Λ := by linarith
    calc
      ((γ 0 - 1) * (1 - interfacialPressure α p * Λ) - p 0 * Λ) / α 0 +
          ((γ 1 - 1) * (1 - interfacialPressure α p * Λ) - p 1 * Λ) / α 1
        = (1 - interfacialPressure α p * Λ) * ((γ 0 - 1) / α 0 + (γ 1 - 1) / α 1) -
            Λ * (p 0 / α 0 + p 1 / α 1) := by ring
      _ = Λ * (R * ((γ 0 - 1) / α 0 + (γ 1 - 1) / α 1) - (p 0 / α 0 + p 1 / α 1)) := by
          rw [h1m]; ring
      _ = 0 := by rw [hR, sub_self, mul_zero]
  have hdp0 : dpdt 0 =
      ((γ 0 - 1) * (1 - interfacialPressure α p * Λ) - p 0 * Λ) / α 0 *
        thermalRelaxation η T 0 := by
    field_simp [hα0]
    linarith
  have hdp1 : dpdt 1 =
      -(((γ 1 - 1) * (1 - interfacialPressure α p * Λ) - p 1 * Λ) / α 1) *
        thermalRelaxation η T 0 := by
    field_simp [hα1]
    linarith
  rw [hdp0, hdp1]
  have hzero := congrArg (· * thermalRelaxation η T 0) hcancel
  linarith

/-- At thermal equilibrium ($\mathcal{Q}_0 = 0$), every $\Lambda \in \mathbb{R}$ satisfies the
pressure-equilibrium thermal-relaxation system with zero rates, showing that
`hQ : thermalRelaxation η T 0 ≠ 0` is necessary for uniqueness in
`thermalRelax_pressureEquil_coeff`. -/
theorem thermalRelax_pressureEquil_at_equil_arbitrary {α p γ T : Fin 2 → ℝ} {η : ℝ}
    (hQ : thermalRelaxation η T 0 = 0) (Λ : ℝ) :
    let dαdt : Fin 2 → ℝ := fun _ ↦ 0
    let dpdt : Fin 2 → ℝ := fun _ ↦ 0
    let dE_dt : Fin 2 → ℝ := fun _ ↦ 0
    (∀ k, dαdt k * p k + α k * dpdt k = (γ k - 1) * dE_dt k) ∧
      (∀ k, dαdt k = Λ * thermalRelaxation η T k) ∧
      (∀ k, dE_dt k = thermalRelaxation η T k - interfacialPressure α p * dαdt k) ∧
      dpdt 0 = dpdt 1 := by
  have hQ1 : thermalRelaxation η T 1 = 0 := by
    linarith [thermalRelaxation_zero_add_one η T]
  refine ⟨fun _ ↦ by ring, fun k ↦ ?_, fun k ↦ ?_, rfl⟩
  · fin_cases k <;> simp [hQ, hQ1]
  · fin_cases k <;> simp [hQ, hQ1]

/-- Component temperature evolution rate $\mathrm{d}T_k/\mathrm{d}t = \widehat{\eta}_k
(T_{k^*} - T_k)$. -/
theorem thermalRelax_temp_rate {α p γ m Cv T dαdt dE_dt dTdt : Fin 2 → ℝ} {η : ℝ}
    (hα : ∀ k, 0 < α k) (hγ : ∀ k, 1 < γ k) (hp : ∀ k, 0 < p k)
    (hm : ∀ k, m k ≠ 0) (hCv : ∀ k, Cv k ≠ 0)
    (hdα : ∀ k, dαdt k = pressureEquilCoeff α p γ * thermalRelaxation η T k)
    (hdE : ∀ k, dE_dt k = thermalRelaxation η T k - interfacialPressure α p * dαdt k)
    (hcal : ∀ k, dE_dt k = m k * Cv k * dTdt k) (k : Fin 2) :
    dTdt k = effectiveThermalRelaxRate α p γ m Cv η k * (T (otherIdx k) - T k) := by
  have hk := hcal k
  rw [hdE k, hdα k] at hk
  simp only [pressureEquilCoeff_def, effectiveThermalRelaxRate_def, thermalRelaxation_def] at hk ⊢
  obtain ⟨_, _, _, hdenom_pos, _⟩ := pressureEquilCoeff_denom_pos_aux hα hγ hp
  have hdenom2 : (p 0 / α 0 + p 1 / α 1) / ((γ 0 - 1) / α 0 + (γ 1 - 1) / α 1) +
      interfacialPressure α p ≠ 0 := by linarith
  have hmk : m k ≠ 0 := hm k
  have hCvk : Cv k ≠ 0 := hCv k
  field_simp [hdenom_pos.ne', hdenom2, hmk, hCvk] at hk ⊢
  linarith

/-! ### 2. Analytical Solution of the Linearized Relaxation ODE System -/

/-- Equilibrium temperature $A = \frac{T_{10}\widehat{\eta}_2 + T_{20}\widehat{\eta}_1}
{\widehat{\eta}_1 + \widehat{\eta}_2}$. -/
@[nolint defsWithUnderscore]
def thermalRelaxEquilTemp (η₁ η₂ T₁₀ T₂₀ : ℝ) : ℝ :=
  (T₁₀ * η₂ + T₂₀ * η₁) / (η₁ + η₂)

theorem thermalRelaxEquilTemp_def (η₁ η₂ T₁₀ T₂₀ : ℝ) :
    thermalRelaxEquilTemp η₁ η₂ T₁₀ T₂₀ = (T₁₀ * η₂ + T₂₀ * η₁) / (η₁ + η₂) := by rfl

/-- Decaying amplitude coefficient
$B(t) = \frac{(T_{10} - T_{20}) e^{-(\widehat{\eta}_1 + \widehat{\eta}_2) t}}
{\widehat{\eta}_1 + \widehat{\eta}_2}$. -/
@[nolint defsWithUnderscore]
def thermalRelaxAmpCoeff (η₁ η₂ T₁₀ T₂₀ t : ℝ) : ℝ :=
  ((T₁₀ - T₂₀) * Real.exp (-(η₁ + η₂) * t)) / (η₁ + η₂)

theorem thermalRelaxAmpCoeff_def (η₁ η₂ T₁₀ T₂₀ t : ℝ) :
    thermalRelaxAmpCoeff η₁ η₂ T₁₀ T₂₀ t =
      ((T₁₀ - T₂₀) * Real.exp (-(η₁ + η₂) * t)) / (η₁ + η₂) := by rfl

/-- Exact analytical temperature evolution of component $1$:
$T_1(t) = A + B(t)\widehat{\eta}_1$. -/
@[nolint defsWithUnderscore]
def thermalRelaxTemp1 (η₁ η₂ T₁₀ T₂₀ t : ℝ) : ℝ :=
  thermalRelaxEquilTemp η₁ η₂ T₁₀ T₂₀ + thermalRelaxAmpCoeff η₁ η₂ T₁₀ T₂₀ t * η₁

theorem thermalRelaxTemp1_def (η₁ η₂ T₁₀ T₂₀ t : ℝ) :
    thermalRelaxTemp1 η₁ η₂ T₁₀ T₂₀ t =
      thermalRelaxEquilTemp η₁ η₂ T₁₀ T₂₀ + thermalRelaxAmpCoeff η₁ η₂ T₁₀ T₂₀ t * η₁ := by rfl

/-- Exact analytical temperature evolution of component $2$:
$T_2(t) = A - B(t)\widehat{\eta}_2$. -/
@[nolint defsWithUnderscore]
def thermalRelaxTemp2 (η₁ η₂ T₁₀ T₂₀ t : ℝ) : ℝ :=
  thermalRelaxEquilTemp η₁ η₂ T₁₀ T₂₀ - thermalRelaxAmpCoeff η₁ η₂ T₁₀ T₂₀ t * η₂

theorem thermalRelaxTemp2_def (η₁ η₂ T₁₀ T₂₀ t : ℝ) :
    thermalRelaxTemp2 η₁ η₂ T₁₀ T₂₀ t =
      thermalRelaxEquilTemp η₁ η₂ T₁₀ T₂₀ - thermalRelaxAmpCoeff η₁ η₂ T₁₀ T₂₀ t * η₂ := by rfl

/-- Initial condition $T_1(0) = T_{10}$. -/
theorem thermalRelaxTemp1_zero {η₁ η₂ : ℝ} (hη : η₁ + η₂ ≠ 0) (T₁₀ T₂₀ : ℝ) :
    thermalRelaxTemp1 η₁ η₂ T₁₀ T₂₀ 0 = T₁₀ := by
  simp only [thermalRelaxTemp1_def, thermalRelaxEquilTemp_def, thermalRelaxAmpCoeff_def,
    mul_zero, Real.exp_zero, mul_one]
  field_simp [hη]
  ring

/-- Initial condition $T_2(0) = T_{20}$. -/
theorem thermalRelaxTemp2_zero {η₁ η₂ : ℝ} (hη : η₁ + η₂ ≠ 0) (T₁₀ T₂₀ : ℝ) :
    thermalRelaxTemp2 η₁ η₂ T₁₀ T₂₀ 0 = T₂₀ := by
  simp only [thermalRelaxTemp2_def, thermalRelaxEquilTemp_def, thermalRelaxAmpCoeff_def,
    mul_zero, Real.exp_zero, mul_one]
  field_simp [hη]
  ring

/-- Temperature difference decays exponentially:
$T_1(t) - T_2(t) = (T_{10} - T_{20}) e^{-(\widehat{\eta}_1 + \widehat{\eta}_2) t}$. -/
theorem thermalRelaxTemp_diff {η₁ η₂ : ℝ} (hη : η₁ + η₂ ≠ 0) (T₁₀ T₂₀ t : ℝ) :
    thermalRelaxTemp1 η₁ η₂ T₁₀ T₂₀ t - thermalRelaxTemp2 η₁ η₂ T₁₀ T₂₀ t =
      (T₁₀ - T₂₀) * Real.exp (-(η₁ + η₂) * t) := by
  simp only [thermalRelaxTemp1_def, thermalRelaxTemp2_def, thermalRelaxAmpCoeff_def]
  field_simp [hη]
  ring

/-- Conservation invariant $\widehat{\eta}_2 T_1(t) + \widehat{\eta}_1 T_2(t) =
\widehat{\eta}_2 T_{10} + \widehat{\eta}_1 T_{20}$. -/
theorem thermalRelaxTemp_weighted_sum {η₁ η₂ : ℝ} (hη : η₁ + η₂ ≠ 0) (T₁₀ T₂₀ t : ℝ) :
    η₂ * thermalRelaxTemp1 η₁ η₂ T₁₀ T₂₀ t + η₁ * thermalRelaxTemp2 η₁ η₂ T₁₀ T₂₀ t =
      η₂ * T₁₀ + η₁ * T₂₀ := by
  simp only [thermalRelaxTemp1_def, thermalRelaxTemp2_def, thermalRelaxEquilTemp_def,
    thermalRelaxAmpCoeff_def]
  field_simp [hη]
  ring

private lemma hasDerivAt_thermalRelaxAmpCoeff (η₁ η₂ T₁₀ T₂₀ t : ℝ) :
    HasDerivAt (thermalRelaxAmpCoeff η₁ η₂ T₁₀ T₂₀)
      (-(η₁ + η₂) * thermalRelaxAmpCoeff η₁ η₂ T₁₀ T₂₀ t) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ -(η₁ + η₂) * s) (-(η₁ + η₂)) t :=
    ((hasDerivAt_id t).const_mul (-(η₁ + η₂))).congr_deriv (by ring)
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-(η₁ + η₂) * s))
      (Real.exp (-(η₁ + η₂) * t) * -(η₁ + η₂)) t :=
    (Real.hasDerivAt_exp (-(η₁ + η₂) * t)).comp t hlin
  have hmul := hexp.const_mul (T₁₀ - T₂₀)
  have hdiv := hmul.div_const (η₁ + η₂)
  refine hdiv.congr_deriv ?_
  simp only [thermalRelaxAmpCoeff_def]
  ring

/-- Exact ODE verification for component $1$:
$\frac{\mathrm{d}T_1}{\mathrm{d}t}(t) = \widehat{\eta}_1 \bigl(T_2(t) - T_1(t)\bigr)$. -/
theorem hasDerivAt_thermalRelaxTemp1 {η₁ η₂ : ℝ} (hη : η₁ + η₂ ≠ 0) (T₁₀ T₂₀ t : ℝ) :
    HasDerivAt (thermalRelaxTemp1 η₁ η₂ T₁₀ T₂₀)
      (η₁ * (thermalRelaxTemp2 η₁ η₂ T₁₀ T₂₀ t - thermalRelaxTemp1 η₁ η₂ T₁₀ T₂₀ t)) t := by
  have hB := (hasDerivAt_thermalRelaxAmpCoeff η₁ η₂ T₁₀ T₂₀ t).mul_const η₁
  have hT1 := hB.const_add (thermalRelaxEquilTemp η₁ η₂ T₁₀ T₂₀)
  refine hT1.congr_deriv ?_
  simp only [thermalRelaxTemp1_def, thermalRelaxTemp2_def, thermalRelaxAmpCoeff_def]
  field_simp [hη]
  ring

/-- Exact ODE verification for component $2$:
$\frac{\mathrm{d}T_2}{\mathrm{d}t}(t) = \widehat{\eta}_2 \bigl(T_1(t) - T_2(t)\bigr)$. -/
theorem hasDerivAt_thermalRelaxTemp2 {η₁ η₂ : ℝ} (hη : η₁ + η₂ ≠ 0) (T₁₀ T₂₀ t : ℝ) :
    HasDerivAt (thermalRelaxTemp2 η₁ η₂ T₁₀ T₂₀)
      (η₂ * (thermalRelaxTemp1 η₁ η₂ T₁₀ T₂₀ t - thermalRelaxTemp2 η₁ η₂ T₁₀ T₂₀ t)) t := by
  have hB := (hasDerivAt_thermalRelaxAmpCoeff η₁ η₂ T₁₀ T₂₀ t).mul_const η₂
  have hT2 := hB.const_sub (thermalRelaxEquilTemp η₁ η₂ T₁₀ T₂₀)
  refine hT2.congr_deriv ?_
  simp only [thermalRelaxTemp1_def, thermalRelaxTemp2_def, thermalRelaxAmpCoeff_def]
  field_simp [hη]
  ring

/-- Asymptotic relaxation of $T_1(t)$ to the equilibrium temperature $A$ as $t \to \infty$
when $\widehat{\eta}_1 + \widehat{\eta}_2 > 0$. -/
theorem tendsto_thermalRelaxTemp1_atTop {η₁ η₂ : ℝ} (hη : 0 < η₁ + η₂) (T₁₀ T₂₀ : ℝ) :
    Tendsto (thermalRelaxTemp1 η₁ η₂ T₁₀ T₂₀) atTop
      (𝓝 (thermalRelaxEquilTemp η₁ η₂ T₁₀ T₂₀)) := by
  have hlin : Tendsto (fun t : ℝ ↦ -(η₁ + η₂) * t) atTop atBot :=
    Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hη) tendsto_id
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-(η₁ + η₂) * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp hlin
  have hB : Tendsto (fun t : ℝ ↦ thermalRelaxAmpCoeff η₁ η₂ T₁₀ T₂₀ t * η₁) atTop (𝓝 0) := by
    simpa [thermalRelaxAmpCoeff_def] using
      ((hexp.const_mul (T₁₀ - T₂₀)).div_const (η₁ + η₂)).mul_const η₁
  have hfn : thermalRelaxTemp1 η₁ η₂ T₁₀ T₂₀ =
      fun t ↦ thermalRelaxEquilTemp η₁ η₂ T₁₀ T₂₀ + thermalRelaxAmpCoeff η₁ η₂ T₁₀ T₂₀ t * η₁ :=
    rfl
  rw [hfn]
  simpa only [add_zero] using hB.const_add (thermalRelaxEquilTemp η₁ η₂ T₁₀ T₂₀)

/-- Asymptotic relaxation of $T_2(t)$ to the equilibrium temperature $A$ as $t \to \infty$
when $\widehat{\eta}_1 + \widehat{\eta}_2 > 0$. -/
theorem tendsto_thermalRelaxTemp2_atTop {η₁ η₂ : ℝ} (hη : 0 < η₁ + η₂) (T₁₀ T₂₀ : ℝ) :
    Tendsto (thermalRelaxTemp2 η₁ η₂ T₁₀ T₂₀) atTop
      (𝓝 (thermalRelaxEquilTemp η₁ η₂ T₁₀ T₂₀)) := by
  have hlin : Tendsto (fun t : ℝ ↦ -(η₁ + η₂) * t) atTop atBot :=
    Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hη) tendsto_id
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-(η₁ + η₂) * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp hlin
  have hB : Tendsto (fun t : ℝ ↦ thermalRelaxAmpCoeff η₁ η₂ T₁₀ T₂₀ t * η₂) atTop (𝓝 0) := by
    simpa [thermalRelaxAmpCoeff_def] using
      ((hexp.const_mul (T₁₀ - T₂₀)).div_const (η₁ + η₂)).mul_const η₂
  have hfn : thermalRelaxTemp2 η₁ η₂ T₁₀ T₂₀ =
      fun t ↦ thermalRelaxEquilTemp η₁ η₂ T₁₀ T₂₀ - thermalRelaxAmpCoeff η₁ η₂ T₁₀ T₂₀ t * η₂ :=
    rfl
  rw [hfn]
  simpa only [sub_zero] using
    (tendsto_const_nhds (x := thermalRelaxEquilTemp η₁ η₂ T₁₀ T₂₀)).sub hB

/-! ### 3. Pressure-Equilibrium Mass-Diffusion Volume-Fraction Evolution -/

/-- Pressure-equilibrium volume-fraction evolution rate $\partial_t \alpha_0$ during mass
diffusion. -/
@[nolint defsWithUnderscore]
def massDiffusionVolFracRate (α ρ p G C E : Fin 2 → ℝ) : ℝ :=
  ((G 0 * E 0 / α 0 - G 1 * E 1 / α 1) +
      (p 0 * C 0 / (α 0 * ρ 0) - p 1 * C 1 / (α 1 * ρ 1))) /
    ((G 0 / α 0 + G 1 / α 1) * interfacialPressure α p + (p 0 / α 0 + p 1 / α 1))

theorem massDiffusionVolFracRate_def (α ρ p G C E : Fin 2 → ℝ) :
    massDiffusionVolFracRate α ρ p G C E =
      ((G 0 * E 0 / α 0 - G 1 * E 1 / α 1) +
          (p 0 * C 0 / (α 0 * ρ 0) - p 1 * C 1 / (α 1 * ρ 1))) /
        ((G 0 / α 0 + G 1 / α 1) * interfacialPressure α p + (p 0 / α 0 + p 1 / α 1)) := by rfl

/-- Exact derivation of the pressure-equilibrium volume-fraction rate under polytropic EOS
$p_k = G_k \rho_k e_k$, $\partial_t \alpha_0 + \partial_t \alpha_1 = 0$,
$\partial_t(\alpha_k \rho_k) = \mathcal{C}_k$,
$\alpha_k \rho_k \partial_t e_k = \mathcal{E}_k - p_I \partial_t \alpha_k$, and
$\partial_t p_0 = \partial_t p_1$. -/
theorem massDiffusionVolFracRate_eq
    {α ρ e p G C E dαdt dρdt dedt dpdt : Fin 2 → ℝ}
    (hα_pos : ∀ k, 0 < α k) (hρ_pos : ∀ k, 0 < ρ k)
    (hG_pos : ∀ k, 0 < G k) (hp_pos : ∀ k, 0 < p k)
    (hdα_sum : dαdt 0 + dαdt 1 = 0)
    (hEOS : ∀ k, p k = G k * ρ k * e k)
    (hEOS_dt : ∀ k, dpdt k = G k * dρdt k * e k + G k * ρ k * dedt k)
    (hmass : ∀ k, dαdt k * ρ k + α k * dρdt k = C k)
    (hen : ∀ k, α k * ρ k * dedt k = E k - interfacialPressure α p * dαdt k)
    (hpeq : dpdt 0 = dpdt 1) :
    dαdt 0 = massDiffusionVolFracRate α ρ p G C E := by
  have hdp : ∀ k, dpdt k =
      G k * E k / α k + p k * C k / (α k * ρ k) -
        (G k * interfacialPressure α p / α k + p k / α k) * dαdt k := by
    intro k
    have hαk : α k ≠ 0 := (hα_pos k).ne'
    have hρk : ρ k ≠ 0 := (hρ_pos k).ne'
    have hdρ : dρdt k = (C k - dαdt k * ρ k) / α k := by
      have hm := hmass k
      field_simp [hαk]
      linarith
    have hde : dedt k = (E k - interfacialPressure α p * dαdt k) / (α k * ρ k) := by
      have he := hen k
      field_simp [hαk, hρk]
      linarith
    rw [hEOS_dt k, hdρ, hde, hEOS k]
    field_simp [hαk, hρk]
    ring
  have h0 := hdp 0
  have h1 := hdp 1
  have hdα1 : dαdt 1 = -dαdt 0 := by linarith
  rw [h0, h1, hdα1] at hpeq
  have hpI_nonneg : 0 ≤ interfacialPressure α p := by
    rw [interfacialPressure_def]
    have := (hα_pos 0).le; have := (hα_pos 1).le
    have := (hp_pos 0).le; have := (hp_pos 1).le
    positivity
  have hdenom_pos : 0 < (G 0 / α 0 + G 1 / α 1) * interfacialPressure α p +
      (p 0 / α 0 + p 1 / α 1) := by
    have := hα_pos 0; have := hα_pos 1
    have := hG_pos 0; have := hG_pos 1
    have := hp_pos 0; have := hp_pos 1
    positivity
  have hlin : dαdt 0 * ((G 0 / α 0 + G 1 / α 1) * interfacialPressure α p +
      (p 0 / α 0 + p 1 / α 1)) =
      (G 0 * interfacialPressure α p / α 0 + p 0 / α 0) * dαdt 0 -
        (G 1 * interfacialPressure α p / α 1 + p 1 / α 1) * -dαdt 0 := by ring
  rw [massDiffusionVolFracRate_def, eq_div_iff hdenom_pos.ne']
  linarith [hpeq, hlin]

/-- Counterexample showing why the mass-diffusion volume-fraction rate requires the
non-conservative balance
$\alpha_k \rho_k \partial_t e_k = \mathcal{E}_k - p_I \partial_t \alpha_k$ rather than the
conservative form $\partial_t(\alpha_k \rho_k e_k) = \mathcal{E}_k - p_I \partial_t \alpha_k$:
when $\mathcal{C}_0 = 1$, $\mathcal{C}_1 = -1$, and $\mathcal{E}_k = 0$, the conservative form
forces $\partial_t \alpha_0 = 0 \ne 1/2$. -/
theorem massDiffusionVolFracRate_conservative_counterexample :
    let α : Fin 2 → ℝ := fun _ ↦ 1 / 2
    let ρ : Fin 2 → ℝ := fun _ ↦ 1
    let e : Fin 2 → ℝ := fun _ ↦ 1
    let p : Fin 2 → ℝ := fun _ ↦ 1
    let G : Fin 2 → ℝ := fun _ ↦ 1
    let C : Fin 2 → ℝ := ![1, -1]
    let E : Fin 2 → ℝ := fun _ ↦ 0
    ∀ dαdt dρdt dedt dpdt : Fin 2 → ℝ,
      dαdt 0 + dαdt 1 = 0 →
      (∀ k, dpdt k = G k * dρdt k * e k + G k * ρ k * dedt k) →
      (∀ k, dαdt k * ρ k + α k * dρdt k = C k) →
      (∀ k, C k * e k + α k * ρ k * dedt k = E k - interfacialPressure α p * dαdt k) →
      dpdt 0 = dpdt 1 →
      dαdt 0 = 0 ∧ massDiffusionVolFracRate α ρ p G C E = 1 / 2 := by
  intro α ρ e p G C E dαdt dρdt dedt dpdt hdα_sum hEOS_dt hmass hen_cons hpeq
  have h0 := hEOS_dt 0
  have h1 := hEOS_dt 1
  have hm0 := hmass 0
  have hm1 := hmass 1
  have he0 := hen_cons 0
  have he1 := hen_cons 1
  simp only [α, ρ, e, p, G, C, E, Matrix.cons_val_zero, Matrix.cons_val_one,
    interfacialPressure_def] at h0 h1 hm0 hm1 he0 he1
  constructor
  · linarith
  · simp [massDiffusionVolFracRate_def, α, ρ, p, G, C, E, interfacialPressure_def]
    norm_num

/-- Non-vacuity witness showing that the five hypotheses of
`massDiffusionVolFracRate_conservative_counterexample` are jointly satisfiable. -/
theorem massDiffusionVolFracRate_conservative_counterexample_nonvacuous :
    let α : Fin 2 → ℝ := fun _ ↦ 1 / 2
    let ρ : Fin 2 → ℝ := fun _ ↦ 1
    let e : Fin 2 → ℝ := fun _ ↦ 1
    let p : Fin 2 → ℝ := fun _ ↦ 1
    let G : Fin 2 → ℝ := fun _ ↦ 1
    let C : Fin 2 → ℝ := ![1, -1]
    let E : Fin 2 → ℝ := fun _ ↦ 0
    ∃ dαdt dρdt dedt dpdt : Fin 2 → ℝ,
      dαdt 0 + dαdt 1 = 0 ∧
      (∀ k, dpdt k = G k * dρdt k * e k + G k * ρ k * dedt k) ∧
      (∀ k, dαdt k * ρ k + α k * dρdt k = C k) ∧
      (∀ k, C k * e k + α k * ρ k * dedt k = E k - interfacialPressure α p * dαdt k) ∧
      dpdt 0 = dpdt 1 := by
  refine ⟨![0, 0], ![2, -2], ![-2, 2], ![0, 0], ?_, ?_, ?_, ?_, rfl⟩
  · simp
  · intro k; fin_cases k <;> norm_num
  · intro k; fin_cases k <;> norm_num
  · intro k; fin_cases k <;> simp [interfacialPressure_def]

/-- Non-vacuity witness showing that all hypotheses of `massDiffusionVolFracRate_eq` are jointly
satisfiable with non-zero mass diffusion $\mathcal{C}_0 = 1$ and $\partial_t \alpha_0 = 1/2$. -/
theorem massDiffusionVolFracRate_eq_nonvacuous :
    ∃ α ρ e p G C E dαdt dρdt dedt dpdt : Fin 2 → ℝ,
      (∀ k, 0 < α k) ∧ (∀ k, 0 < ρ k) ∧ (∀ k, 0 < G k) ∧ (∀ k, 0 < p k) ∧
      dαdt 0 + dαdt 1 = 0 ∧
      (∀ k, p k = G k * ρ k * e k) ∧
      (∀ k, dpdt k = G k * dρdt k * e k + G k * ρ k * dedt k) ∧
      (∀ k, dαdt k * ρ k + α k * dρdt k = C k) ∧
      (∀ k, α k * ρ k * dedt k = E k - interfacialPressure α p * dαdt k) ∧
      dpdt 0 = dpdt 1 ∧ dαdt 0 = 1 / 2 := by
  refine ⟨fun _ ↦ 1 / 2, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1, ![1, -1],
    fun _ ↦ 0, ![1 / 2, -1 / 2], ![1, -1], ![-1, 1], ![0, 0], ?_⟩
  refine ⟨fun _ ↦ by norm_num, fun _ ↦ zero_lt_one, fun _ ↦ zero_lt_one, fun _ ↦ zero_lt_one,
    by norm_num, fun _ ↦ by norm_num, ?_, ?_, ?_, rfl, by norm_num⟩
  · intro k; fin_cases k <;> norm_num
  · intro k; fin_cases k <;> norm_num
  · intro k; fin_cases k <;> simp [interfacialPressure_def] <;> norm_num

/-! ### 4. Exact 1D Error-Function Binary Diffusion Solution -/

/-- Similarity width $\delta(t) = \sqrt{4 D t + h_0^2}$. -/
@[nolint defsWithUnderscore]
def erfDiffusionWidth (D h₀ t : ℝ) : ℝ :=
  Real.sqrt (4 * D * t + h₀ ^ 2)

theorem erfDiffusionWidth_def (D h₀ t : ℝ) :
    erfDiffusionWidth D h₀ t = Real.sqrt (4 * D * t + h₀ ^ 2) := by rfl

/-- Exact 1D binary diffusion density profile
$$\rho(x, t) = \frac{1}{2}(\rho_1 + \rho_2) - \frac{1}{2}(\rho_1 - \rho_2)
\mathrm{erf}\!\left(\frac{x - x_0}{\sqrt{4 D t + h_0^2}}\right).$$ -/
@[nolint defsWithUnderscore]
def erfDiffusionDensity (ρ₁ ρ₂ x₀ D h₀ x t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (ρ₁ + ρ₂) -
    (1 / 2 : ℝ) * (ρ₁ - ρ₂) * TauCeti.Real.erf ((x - x₀) / erfDiffusionWidth D h₀ t)

theorem erfDiffusionDensity_def (ρ₁ ρ₂ x₀ D h₀ x t : ℝ) :
    erfDiffusionDensity ρ₁ ρ₂ x₀ D h₀ x t =
      (1 / 2 : ℝ) * (ρ₁ + ρ₂) -
        (1 / 2 : ℝ) * (ρ₁ - ρ₂) * TauCeti.Real.erf ((x - x₀) / erfDiffusionWidth D h₀ t) := by rfl

/-- Positivity of the 1D error-function density profile whenever $\rho_1 > 0$ and $\rho_2 > 0$. -/
theorem erfDiffusionDensity_pos {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) (x₀ D h₀ x t : ℝ) :
    0 < erfDiffusionDensity ρ₁ ρ₂ x₀ D h₀ x t := by
  rw [erfDiffusionDensity_def]
  set z := TauCeti.Real.erf ((x - x₀) / erfDiffusionWidth D h₀ t)
  have hz_lt : z < 1 := TauCeti.Real.erf_lt_one _
  have hz_gt : -1 < z := TauCeti.Real.neg_one_lt_erf _
  have h1 : 0 < (1 / 2 : ℝ) * (1 - z) := by linarith
  have h2 : 0 < (1 / 2 : ℝ) * (1 + z) := by linarith
  have hrew : (1 / 2 : ℝ) * (ρ₁ + ρ₂) - (1 / 2 : ℝ) * (ρ₁ - ρ₂) * z =
      (1 / 2 : ℝ) * (1 - z) * ρ₁ + (1 / 2 : ℝ) * (1 + z) * ρ₂ := by ring
  rw [hrew]
  positivity

/-- Mass-weighted diffusion velocity $u(x, t) = -\frac{D}{\rho(x, t)} \partial_x \rho(x, t)$.
-/
@[nolint defsWithUnderscore]
def erfDiffusionVelocity (ρ₁ ρ₂ x₀ D h₀ x t : ℝ) : ℝ :=
  -(D / erfDiffusionDensity ρ₁ ρ₂ x₀ D h₀ x t) *
    deriv (fun y ↦ erfDiffusionDensity ρ₁ ρ₂ x₀ D h₀ y t) x

theorem erfDiffusionVelocity_def (ρ₁ ρ₂ x₀ D h₀ x t : ℝ) :
    erfDiffusionVelocity ρ₁ ρ₂ x₀ D h₀ x t =
      -(D / erfDiffusionDensity ρ₁ ρ₂ x₀ D h₀ x t) *
        deriv (fun y ↦ erfDiffusionDensity ρ₁ ρ₂ x₀ D h₀ y t) x := by rfl

private lemma erfDiffusionWidth_pos {D h₀ t : ℝ} (hD : 0 ≤ D) (hh : 0 < h₀) (ht : 0 ≤ t) :
    0 < erfDiffusionWidth D h₀ t := by
  rw [erfDiffusionWidth_def]
  exact Real.sqrt_pos.mpr (by positivity)

/-- Spatial derivative $\partial_x \rho(x, t)$ under $D \ge 0$, $h_0 > 0$, $t \ge 0$. -/
theorem hasDerivAt_erfDiffusionDensity_x {D h₀ t : ℝ}
    (_hD : 0 ≤ D) (_hh : 0 < h₀) (_ht : 0 ≤ t) (ρ₁ ρ₂ x₀ x : ℝ) :
    HasDerivAt (fun y ↦ erfDiffusionDensity ρ₁ ρ₂ x₀ D h₀ y t)
      (-(1 / 2 : ℝ) * (ρ₁ - ρ₂) *
        (2 / √Real.pi * Real.exp (-((x - x₀) / erfDiffusionWidth D h₀ t) ^ 2) /
          erfDiffusionWidth D h₀ t)) x := by
  have hz : HasDerivAt (fun y ↦ (y - x₀) / erfDiffusionWidth D h₀ t)
      (1 / erfDiffusionWidth D h₀ t) x :=
    (((hasDerivAt_id x).sub_const x₀).div_const (erfDiffusionWidth D h₀ t)).congr_deriv (by ring)
  have herf := (TauCeti.Real.hasDerivAt_erf ((x - x₀) / erfDiffusionWidth D h₀ t)).comp x hz
  have hmul := herf.const_mul ((1 / 2 : ℝ) * (ρ₁ - ρ₂))
  have hsub := hmul.const_sub ((1 / 2 : ℝ) * (ρ₁ + ρ₂))
  refine hsub.congr_deriv ?_
  ring

/-- Second spatial derivative $\partial_x^2 \rho(x, t)$ under $D \ge 0$, $h_0 > 0$, $t \ge 0$. -/
theorem hasDerivAt_erfDiffusionDensity_xx {D h₀ t : ℝ}
    (hD : 0 ≤ D) (hh : 0 < h₀) (ht : 0 ≤ t) (ρ₁ ρ₂ x₀ x : ℝ) :
    HasDerivAt (fun y ↦ deriv (fun z ↦ erfDiffusionDensity ρ₁ ρ₂ x₀ D h₀ z t) y)
      ((ρ₁ - ρ₂) * (x - x₀) *
        (2 / √Real.pi * Real.exp (-((x - x₀) / erfDiffusionWidth D h₀ t) ^ 2)) /
        erfDiffusionWidth D h₀ t ^ 3) x := by
  have hderiv_eq : (fun y ↦ deriv (fun z ↦ erfDiffusionDensity ρ₁ ρ₂ x₀ D h₀ z t) y) =
      fun y ↦ -(1 / 2 : ℝ) * (ρ₁ - ρ₂) *
        (2 / √Real.pi * Real.exp (-((y - x₀) / erfDiffusionWidth D h₀ t) ^ 2) /
          erfDiffusionWidth D h₀ t) := by
    ext y
    exact (hasDerivAt_erfDiffusionDensity_x hD hh ht ρ₁ ρ₂ x₀ y).deriv
  rw [hderiv_eq]
  have hz : HasDerivAt (fun y ↦ (y - x₀) / erfDiffusionWidth D h₀ t)
      (1 / erfDiffusionWidth D h₀ t) x :=
    (((hasDerivAt_id x).sub_const x₀).div_const (erfDiffusionWidth D h₀ t)).congr_deriv (by ring)
  have hsq : HasDerivAt (fun y ↦ -((y - x₀) / erfDiffusionWidth D h₀ t) ^ 2)
      (-(2 * ((x - x₀) / erfDiffusionWidth D h₀ t) * (1 / erfDiffusionWidth D h₀ t))) x :=
    ((hz.pow 2).neg).congr_deriv (by ring)
  have hexp := (Real.hasDerivAt_exp (-((x - x₀) / erfDiffusionWidth D h₀ t) ^ 2)).comp x hsq
  have h1 := ((hexp.const_mul (2 / √Real.pi)).div_const (erfDiffusionWidth D h₀ t)).const_mul
    (-(1 / 2 : ℝ) * (ρ₁ - ρ₂))
  refine h1.congr_deriv ?_
  ring

/-- Temporal derivative $\partial_t \rho(x, t)$. -/
theorem hasDerivAt_erfDiffusionDensity_t {D h₀ t : ℝ} (hD : 0 ≤ D) (hh : 0 < h₀) (ht : 0 ≤ t)
    (ρ₁ ρ₂ x₀ x : ℝ) :
    HasDerivAt (fun s ↦ erfDiffusionDensity ρ₁ ρ₂ x₀ D h₀ x s)
      (D * (ρ₁ - ρ₂) * (x - x₀) *
        (2 / √Real.pi * Real.exp (-((x - x₀) / erfDiffusionWidth D h₀ t) ^ 2)) /
        erfDiffusionWidth D h₀ t ^ 3) t := by
  have hpos : 0 < 4 * D * t + h₀ ^ 2 := by positivity
  have hlin : HasDerivAt (fun s : ℝ ↦ 4 * D * s + h₀ ^ 2) (4 * D) t :=
    (((hasDerivAt_id t).const_mul (4 * D)).add_const (h₀ ^ 2)).congr_deriv (by ring)
  have hw : HasDerivAt (erfDiffusionWidth D h₀)
      (4 * D / (2 * erfDiffusionWidth D h₀ t)) t :=
    (((Real.hasDerivAt_sqrt hpos.ne').comp t hlin).congr_deriv
      (by simp only [erfDiffusionWidth_def]; ring))
  have hw_ne : erfDiffusionWidth D h₀ t ≠ 0 := (erfDiffusionWidth_pos hD hh ht).ne'
  have hz : HasDerivAt (fun s ↦ (x - x₀) / erfDiffusionWidth D h₀ s)
      (-(x - x₀) * (4 * D / (2 * erfDiffusionWidth D h₀ t)) /
        erfDiffusionWidth D h₀ t ^ 2) t := by
    have hinv := (hw.inv hw_ne).const_mul (x - x₀)
    have hfn : (fun y ↦ (x - x₀) * (erfDiffusionWidth D h₀)⁻¹ y) =
        fun s ↦ (x - x₀) / erfDiffusionWidth D h₀ s := by
      ext s; simp [div_eq_mul_inv]
    rw [hfn] at hinv
    refine hinv.congr_deriv ?_
    ring
  have herf := (TauCeti.Real.hasDerivAt_erf ((x - x₀) / erfDiffusionWidth D h₀ t)).comp t hz
  have h1 := (herf.const_mul ((1 / 2 : ℝ) * (ρ₁ - ρ₂))).const_sub ((1 / 2 : ℝ) * (ρ₁ + ρ₂))
  refine h1.congr_deriv ?_
  field_simp [hw_ne]
  ring

/-- The 1D error-function profile solves the diffusion equation
$\partial_t \rho(x, t) = D \, \partial_x^2 \rho(x, t)$. -/
theorem erfDiffusionDensity_heat_eq {D h₀ t : ℝ} (hD : 0 ≤ D) (hh : 0 < h₀) (ht : 0 ≤ t)
    (ρ₁ ρ₂ x₀ x : ℝ) :
    deriv (fun s ↦ erfDiffusionDensity ρ₁ ρ₂ x₀ D h₀ x s) t =
      D * deriv (fun y ↦ deriv (fun z ↦ erfDiffusionDensity ρ₁ ρ₂ x₀ D h₀ z t) y) x := by
  rw [(hasDerivAt_erfDiffusionDensity_t hD hh ht ρ₁ ρ₂ x₀ x).deriv,
    (hasDerivAt_erfDiffusionDensity_xx hD hh ht ρ₁ ρ₂ x₀ x).deriv]
  ring

/-- With the mass-weighted diffusion velocity $u = -\frac{D}{\rho} \partial_x \rho$, the
profile satisfies exact mass conservation
$\partial_t \rho(x, t) + \partial_x (\rho(x, t) u(x, t)) = 0$. -/
theorem erfDiffusionDensity_continuity_eq {D h₀ t : ℝ} (hD : 0 ≤ D) (hh : 0 < h₀) (ht : 0 ≤ t)
    {ρ₁ ρ₂ x₀ x : ℝ} (hρ_ne : erfDiffusionDensity ρ₁ ρ₂ x₀ D h₀ x t ≠ 0) :
    deriv (fun s ↦ erfDiffusionDensity ρ₁ ρ₂ x₀ D h₀ x s) t +
      deriv (fun y ↦ erfDiffusionDensity ρ₁ ρ₂ x₀ D h₀ y t *
        erfDiffusionVelocity ρ₁ ρ₂ x₀ D h₀ y t) x = 0 := by
  have hcont : ContinuousAt (fun y ↦ erfDiffusionDensity ρ₁ ρ₂ x₀ D h₀ y t) x :=
    (hasDerivAt_erfDiffusionDensity_x hD hh ht ρ₁ ρ₂ x₀ x).continuousAt
  have hne_nhds : ∀ᶠ y in 𝓝 x, erfDiffusionDensity ρ₁ ρ₂ x₀ D h₀ y t ≠ 0 :=
    hcont.eventually_ne hρ_ne
  have hflux_eq : ∀ᶠ y in 𝓝 x,
      erfDiffusionDensity ρ₁ ρ₂ x₀ D h₀ y t *
        erfDiffusionVelocity ρ₁ ρ₂ x₀ D h₀ y t =
      -D * deriv (fun z ↦ erfDiffusionDensity ρ₁ ρ₂ x₀ D h₀ z t) y := by
    filter_upwards [hne_nhds] with y hy
    simp only [erfDiffusionVelocity_def]
    field_simp [hy]
  have hderiv_flux :
      deriv (fun y ↦ erfDiffusionDensity ρ₁ ρ₂ x₀ D h₀ y t *
        erfDiffusionVelocity ρ₁ ρ₂ x₀ D h₀ y t) x =
      -D * deriv (fun y ↦ deriv (fun z ↦ erfDiffusionDensity ρ₁ ρ₂ x₀ D h₀ z t) y) x := by
    rw [Filter.EventuallyEq.deriv_eq hflux_eq]
    have hxx := (hasDerivAt_erfDiffusionDensity_xx hD hh ht ρ₁ ρ₂ x₀ x).const_mul (-D)
    rw [hxx.deriv, (hasDerivAt_erfDiffusionDensity_xx hD hh ht ρ₁ ρ₂ x₀ x).deriv]
  rw [hderiv_flux, erfDiffusionDensity_heat_eq hD hh ht ρ₁ ρ₂ x₀ x]
  ring

end

end Papers.arxiv_2304_07799
