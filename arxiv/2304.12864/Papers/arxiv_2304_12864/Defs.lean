module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Y. Mohamed, A. Ahmedou, M. S. B. Elemine Vall,
"Stability analysis of SIR and SIRS models with non monotone incidence function and various
mortality rates", arXiv:2304.12864 (v1), https://arxiv.org/abs/2304.12864v1. Original paper
copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2304_12864/README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Basic

/-!
# Core Definitions for SIR and SIRS Models with Non-Monotone Incidence (`arXiv:2304.12864v1`)

Core mathematical definitions and definitional simp/rewrite lemmas for the SIR epidemic model
with non-monotone incidence rate $g(I) S = \frac{\beta I S}{1 + \alpha I^2}$ and differential
mortality rates $\mu_1, \mu_2, \mu_3$ from Y. Mohamed, A. Ahmedou, and M. S. B. Elemine Vall,
*Stability analysis of SIR and SIRS models with non monotone incidence function and various
mortality rates*, `arXiv:2304.12864v1`
(`Stability_Analysis_2023.tex`).

## Main declarations

* **Incidence and contact functions (Section 1)**: `bilinearIncidence`, `hollingIIIncidence`,
  `liuIncidence`, `liuIncidence_one_two`, `nonmonotoneContact`, `nonmonotoneContact_zero`,
  `nonmonotoneIncidence`.
* **Three-dimensional SIR system and planar reductions (Section 2)**: `sirRecruitment`,
  `sirField3D`, `sirBalancedField3D`, `sum_sirBalancedField3D_eq_zero`,
  `sirUnnormalizedPlanarField`, `sirPlanarField`, `sirPlanarField_fst`, `sirPlanarField_snd`,
  `sirPlanarField_add_eq`.
* **Jacobian, biological simplex, and disease-free trajectory (Sections 2–3)**: `sirJacobian`,
  `sirBiologicalDomain`, `sirPositiveDomain`, `sirDiseaseFreeTrajectory`.
* **Equilibria and basic reproduction number (Sections 3 & 5)**: `sirDFE`, `sirPlanarField_sirDFE`,
  `sirBasicReproductionNumber`, `sirEndemicI`, `sirEndemicS`, `sirEndemicEquilibrium`.

## Source correspondence

* Source file: `Stability_Analysis_2023.tex` (`arXiv:2304.12864v1`).
* Section 1: `\eqref{blieair}`, `\eqref{HollingII}`, `\eqref{Gincidence}`, `\eqref{Inonmonotone}`.
* Section 2: `\eqref{eqmor}`, `\eqref{a}`, `\eqref{b}`, `\eqref{c}`, `\eqref{dd}`, biological
  simplex $D$.
* Section 3 & Section 5: $x_{\mathrm{DFE}} = (1, 0)$, $R_0 = \frac{\beta}{\mu_2 + \gamma}$,
  $J(S, I)$, and explicit endemic equilibrium $x^* = (S^*, I^*)$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_12864

open Matrix Set

/-! ### Incidence Functions and Non-Monotone Contact Rate -/

/-- Bilinear mass-action incidence function $g_1(I) S = \beta I S$. -/
noncomputable def bilinearIncidence (β I S : ℝ) : ℝ := β * I * S

theorem bilinearIncidence_def (β I S : ℝ) : bilinearIncidence β I S = β * I * S := by rfl

/-- Holling type II saturated incidence function $g_2(I) S = \frac{\beta I S}{1 + \alpha I}$. -/
noncomputable def hollingIIIncidence (β α I S : ℝ) : ℝ := β * I * S / (1 + α * I)

theorem hollingIIIncidence_def (β α I S : ℝ) :
    hollingIIIncidence β α I S = β * I * S / (1 + α * I) := by rfl

/-- General nonlinear incidence function $\frac{\beta I^p S}{1 + \alpha I^q}$ of Liu et al. -/
noncomputable def liuIncidence (β α p q I S : ℝ) : ℝ :=
  β * Real.rpow I p * S / (1 + α * Real.rpow I q)

theorem liuIncidence_def (β α p q I S : ℝ) :
    liuIncidence β α p q I S = β * Real.rpow I p * S / (1 + α * Real.rpow I q) := by rfl

/-- Specialization of `liuIncidence` at $p = 1, q = 2$ to the non-monotone incidence
$\frac{\beta I S}{1 + \alpha I^2}$. -/
@[simp, grind =] theorem liuIncidence_one_two (β α I S : ℝ) :
    liuIncidence β α 1 2 I S = β * I * S / (1 + α * I ^ 2) := by
  rw [liuIncidence_def, Real.rpow_eq_pow, Real.rpow_eq_pow, Real.rpow_one, Real.rpow_two]

/-- Non-monotone per-susceptible contact rate $g(I) = \frac{\beta I}{1 + \alpha I^2}$. -/
noncomputable def nonmonotoneContact (β α I : ℝ) : ℝ := β * I / (1 + α * I ^ 2)

theorem nonmonotoneContact_def (β α I : ℝ) :
    nonmonotoneContact β α I = β * I / (1 + α * I ^ 2) := by rfl

@[simp, grind =] theorem nonmonotoneContact_zero (β α : ℝ) : nonmonotoneContact β α 0 = 0 := by
  simp [nonmonotoneContact_def]

/-- Non-monotone incidence function $g(I) S = \frac{\beta S I}{1 + \alpha I^2}$. -/
noncomputable def nonmonotoneIncidence (β α S I : ℝ) : ℝ := β * S * I / (1 + α * I ^ 2)

theorem nonmonotoneIncidence_def (β α S I : ℝ) :
    nonmonotoneIncidence β α S I = β * S * I / (1 + α * I ^ 2) := by rfl

/-! ### Three-Dimensional SIR System and Planar Reductions -/

/-- Population-balancing birth/recruitment rate $b = \mu_1 S + \mu_2 I + \mu_3 R$. -/
noncomputable def sirRecruitment (μ₁ μ₂ μ₃ S I R : ℝ) : ℝ := μ₁ * S + μ₂ * I + μ₃ * R

theorem sirRecruitment_def (μ₁ μ₂ μ₃ S I R : ℝ) :
    sirRecruitment μ₁ μ₂ μ₃ S I R = μ₁ * S + μ₂ * I + μ₃ * R := by rfl

/-- Three-dimensional SIR vector field `\eqref{a}` with constant recruitment $b$, differential
mortality rates $\mu_1, \mu_2, \mu_3$, recovery rate $\gamma$, and non-monotone incidence. -/
noncomputable def sirField3D (b μ₁ μ₂ μ₃ γ β α : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (b - μ₁ * p.1 - β * p.1 * p.2.1 / (1 + α * p.2.1 ^ 2),
   β * p.1 * p.2.1 / (1 + α * p.2.1 ^ 2) - (μ₂ + γ) * p.2.1,
   γ * p.2.1 - μ₃ * p.2.2)

theorem sirField3D_def (b μ₁ μ₂ μ₃ γ β α : ℝ) (p : ℝ × ℝ × ℝ) :
    sirField3D b μ₁ μ₂ μ₃ γ β α p =
      (b - μ₁ * p.1 - β * p.1 * p.2.1 / (1 + α * p.2.1 ^ 2),
       β * p.1 * p.2.1 / (1 + α * p.2.1 ^ 2) - (μ₂ + γ) * p.2.1,
       γ * p.2.1 - μ₃ * p.2.2) := by rfl

/-- Balanced three-dimensional SIR vector field `\eqref{b}` under
$b = \mu_1 S + \mu_2 I + \mu_3 R$. -/
noncomputable def sirBalancedField3D (μ₂ μ₃ γ β α : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (-β * p.1 * p.2.1 / (1 + α * p.2.1 ^ 2) + μ₂ * p.2.1 + μ₃ * p.2.2,
   β * p.1 * p.2.1 / (1 + α * p.2.1 ^ 2) - (μ₂ + γ) * p.2.1,
   γ * p.2.1 - μ₃ * p.2.2)

theorem sirBalancedField3D_def (μ₂ μ₃ γ β α : ℝ) (p : ℝ × ℝ × ℝ) :
    sirBalancedField3D μ₂ μ₃ γ β α p =
      (-β * p.1 * p.2.1 / (1 + α * p.2.1 ^ 2) + μ₂ * p.2.1 + μ₃ * p.2.2,
       β * p.1 * p.2.1 / (1 + α * p.2.1 ^ 2) - (μ₂ + γ) * p.2.1,
       γ * p.2.1 - μ₃ * p.2.2) := by rfl

/-- Component sum of `sirBalancedField3D` vanishes identically: $S' + I' + R' = 0$. -/
@[simp, grind =] theorem sum_sirBalancedField3D_eq_zero (μ₂ μ₃ γ β α : ℝ) (p : ℝ × ℝ × ℝ) :
    (sirBalancedField3D μ₂ μ₃ γ β α p).1 + (sirBalancedField3D μ₂ μ₃ γ β α p).2.1 +
      (sirBalancedField3D μ₂ μ₃ γ β α p).2.2 = 0 := by
  rw [sirBalancedField3D_def]; ring

/-- Unnormalized planar $(S, I)$ SIR vector field `\eqref{c}` with $R = N - S - I$. -/
noncomputable def sirUnnormalizedPlanarField (N μ₂ μ₃ γ β α : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (-β * p.1 * p.2 / (1 + α * p.2 ^ 2) + μ₂ * p.2 + μ₃ * (N - p.1 - p.2),
   β * p.1 * p.2 / (1 + α * p.2 ^ 2) - (μ₂ + γ) * p.2)

theorem sirUnnormalizedPlanarField_def (N μ₂ μ₃ γ β α : ℝ) (p : ℝ × ℝ) :
    sirUnnormalizedPlanarField N μ₂ μ₃ γ β α p =
      (-β * p.1 * p.2 / (1 + α * p.2 ^ 2) + μ₂ * p.2 + μ₃ * (N - p.1 - p.2),
       β * p.1 * p.2 / (1 + α * p.2 ^ 2) - (μ₂ + γ) * p.2) := by rfl

/-- Normalized dimensionless planar SIR vector field `\eqref{dd}` on
$\mathbb{R} \times \mathbb{R}$. -/
noncomputable def sirPlanarField (μ₂ μ₃ γ β α : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (μ₃ + (μ₂ - μ₃) * p.2 - μ₃ * p.1 - β * p.1 * p.2 / (1 + α * p.2 ^ 2),
   β * p.1 * p.2 / (1 + α * p.2 ^ 2) - (μ₂ + γ) * p.2)

theorem sirPlanarField_def (μ₂ μ₃ γ β α : ℝ) (p : ℝ × ℝ) :
    sirPlanarField μ₂ μ₃ γ β α p =
      (μ₃ + (μ₂ - μ₃) * p.2 - μ₃ * p.1 - β * p.1 * p.2 / (1 + α * p.2 ^ 2),
       β * p.1 * p.2 / (1 + α * p.2 ^ 2) - (μ₂ + γ) * p.2) := by rfl

@[simp, grind =] theorem sirPlanarField_fst (μ₂ μ₃ γ β α : ℝ) (p : ℝ × ℝ) :
    (sirPlanarField μ₂ μ₃ γ β α p).1 =
      μ₃ + (μ₂ - μ₃) * p.2 - μ₃ * p.1 - β * p.1 * p.2 / (1 + α * p.2 ^ 2) := by rfl

@[simp, grind =] theorem sirPlanarField_snd (μ₂ μ₃ γ β α : ℝ) (p : ℝ × ℝ) :
    (sirPlanarField μ₂ μ₃ γ β α p).2 =
      β * p.1 * p.2 / (1 + α * p.2 ^ 2) - (μ₂ + γ) * p.2 := by rfl

/-- Sum of the components of `sirPlanarField`:
$S' + I' = \mu_3 (1 - S) - (\mu_3 + \gamma) I$. -/
theorem sirPlanarField_add_eq (μ₂ μ₃ γ β α : ℝ) (p : ℝ × ℝ) :
    (sirPlanarField μ₂ μ₃ γ β α p).1 + (sirPlanarField μ₂ μ₃ γ β α p).2 =
      μ₃ * (1 - p.1) - (μ₃ + γ) * p.2 := by
  rw [sirPlanarField_fst, sirPlanarField_snd]; ring

/-! ### Jacobian, Biological Simplex, and Equilibria -/

/-- Jacobian matrix $J(S, I)$ of `sirPlanarField` at $p = (S, I)$. -/
noncomputable def sirJacobian (μ₂ μ₃ γ β α : ℝ) (p : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then
      if j = 0 then -μ₃ - β * p.2 / (1 + α * p.2 ^ 2)
      else (μ₂ - μ₃) - β * p.1 * (1 - α * p.2 ^ 2) / (1 + α * p.2 ^ 2) ^ 2
    else
      if j = 0 then β * p.2 / (1 + α * p.2 ^ 2)
      else β * p.1 * (1 - α * p.2 ^ 2) / (1 + α * p.2 ^ 2) ^ 2 - (μ₂ + γ)

theorem sirJacobian_def (μ₂ μ₃ γ β α : ℝ) (p : ℝ × ℝ) :
    sirJacobian μ₂ μ₃ γ β α p = Matrix.of fun i j ↦
      if i = 0 then
        if j = 0 then -μ₃ - β * p.2 / (1 + α * p.2 ^ 2)
        else (μ₂ - μ₃) - β * p.1 * (1 - α * p.2 ^ 2) / (1 + α * p.2 ^ 2) ^ 2
      else
        if j = 0 then β * p.2 / (1 + α * p.2 ^ 2)
        else β * p.1 * (1 - α * p.2 ^ 2) / (1 + α * p.2 ^ 2) ^ 2 - (μ₂ + γ) := by rfl

@[simp, grind =] theorem sirJacobian_zero_zero (μ₂ μ₃ γ β α : ℝ) (p : ℝ × ℝ) :
    sirJacobian μ₂ μ₃ γ β α p 0 0 = -μ₃ - β * p.2 / (1 + α * p.2 ^ 2) := by rfl

@[simp, grind =] theorem sirJacobian_zero_one (μ₂ μ₃ γ β α : ℝ) (p : ℝ × ℝ) :
    sirJacobian μ₂ μ₃ γ β α p 0 1 =
      (μ₂ - μ₃) - β * p.1 * (1 - α * p.2 ^ 2) / (1 + α * p.2 ^ 2) ^ 2 := by rfl

@[simp, grind =] theorem sirJacobian_one_zero (μ₂ μ₃ γ β α : ℝ) (p : ℝ × ℝ) :
    sirJacobian μ₂ μ₃ γ β α p 1 0 = β * p.2 / (1 + α * p.2 ^ 2) := by rfl

@[simp, grind =] theorem sirJacobian_one_one (μ₂ μ₃ γ β α : ℝ) (p : ℝ × ℝ) :
    sirJacobian μ₂ μ₃ γ β α p 1 1 =
      β * p.1 * (1 - α * p.2 ^ 2) / (1 + α * p.2 ^ 2) ^ 2 - (μ₂ + γ) := by rfl

/-- Compact biological simplex
$D = \{(S, I) \in \mathbb{R}^2 \mid S \ge 0,\; I \ge 0,\; S + I \le 1\}$. -/
def sirBiologicalDomain : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1}

theorem sirBiologicalDomain_def :
    sirBiologicalDomain = {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1} := by rfl

@[simp, grind =] theorem mem_sirBiologicalDomain_iff {p : ℝ × ℝ} :
    p ∈ sirBiologicalDomain ↔ 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1 := by rfl

/-- Infective subdomain $D_+ = \{(S, I) \in D \mid I > 0\}$ of the biological simplex. -/
def sirPositiveDomain : Set (ℝ × ℝ) := {p ∈ sirBiologicalDomain | 0 < p.2}

theorem sirPositiveDomain_def :
    sirPositiveDomain = {p ∈ sirBiologicalDomain | 0 < p.2} := by rfl

@[simp, grind =] theorem mem_sirPositiveDomain_iff {p : ℝ × ℝ} :
    p ∈ sirPositiveDomain ↔ p ∈ sirBiologicalDomain ∧ 0 < p.2 := by rfl

/-- Explicit closed-form trajectory $(1 + (S_0 - 1) e^{-\mu_3 t}, 0)$ on $\{I = 0\}$. -/
noncomputable def sirDiseaseFreeTrajectory (μ₃ S₀ t : ℝ) : ℝ × ℝ :=
  (1 + (S₀ - 1) * Real.exp (-μ₃ * t), 0)

theorem sirDiseaseFreeTrajectory_def (μ₃ S₀ t : ℝ) :
    sirDiseaseFreeTrajectory μ₃ S₀ t = (1 + (S₀ - 1) * Real.exp (-μ₃ * t), 0) := by rfl

@[simp, grind =] theorem sirDiseaseFreeTrajectory_zero (μ₃ S₀ : ℝ) :
    sirDiseaseFreeTrajectory μ₃ S₀ 0 = (S₀, 0) := by
  simp [sirDiseaseFreeTrajectory_def]

/-- Disease-free equilibrium $x_{\mathrm{DFE}} = (1, 0)$ of `sirPlanarField`. -/
def sirDFE : ℝ × ℝ := (1, 0)

theorem sirDFE_def : sirDFE = (1, 0) := by rfl

@[simp, grind =] theorem sirDFE_fst : sirDFE.1 = 1 := by rfl
@[simp, grind =] theorem sirDFE_snd : sirDFE.2 = 0 := by rfl

theorem sirDFE_mem_sirBiologicalDomain : sirDFE ∈ sirBiologicalDomain := by simp

@[simp, grind =] theorem sirPlanarField_sirDFE (μ₂ μ₃ γ β α : ℝ) :
    sirPlanarField μ₂ μ₃ γ β α sirDFE = 0 := by ext <;> simp

/-- Basic reproduction number $R_0 = \frac{\beta}{\mu_2 + \gamma}$ of the planar SIR system. -/
noncomputable def sirBasicReproductionNumber (μ₂ γ β : ℝ) : ℝ := β / (μ₂ + γ)

theorem sirBasicReproductionNumber_def (μ₂ γ β : ℝ) :
    sirBasicReproductionNumber μ₂ γ β = β / (μ₂ + γ) := by rfl

/-- Infected coordinate $I^*$ of the endemic equilibrium of `sirPlanarField`. -/
noncomputable def sirEndemicI (μ₂ μ₃ γ β α : ℝ) : ℝ :=
  (-(μ₃ + γ) * sirBasicReproductionNumber μ₂ γ β +
    Real.sqrt (((μ₃ + γ) * sirBasicReproductionNumber μ₂ γ β) ^ 2 +
      4 * α * μ₃ ^ 2 * (sirBasicReproductionNumber μ₂ γ β - 1))) /
    (2 * α * μ₃)

theorem sirEndemicI_def (μ₂ μ₃ γ β α : ℝ) :
    sirEndemicI μ₂ μ₃ γ β α =
      (-(μ₃ + γ) * sirBasicReproductionNumber μ₂ γ β +
        Real.sqrt (((μ₃ + γ) * sirBasicReproductionNumber μ₂ γ β) ^ 2 +
          4 * α * μ₃ ^ 2 * (sirBasicReproductionNumber μ₂ γ β - 1))) /
        (2 * α * μ₃) := by rfl

/-- Susceptible coordinate $S^* = \frac{1 + \alpha (I^*)^2}{R_0}$ of the endemic equilibrium. -/
noncomputable def sirEndemicS (μ₂ μ₃ γ β α : ℝ) : ℝ :=
  (1 + α * sirEndemicI μ₂ μ₃ γ β α ^ 2) / sirBasicReproductionNumber μ₂ γ β

theorem sirEndemicS_def (μ₂ μ₃ γ β α : ℝ) :
    sirEndemicS μ₂ μ₃ γ β α =
      (1 + α * sirEndemicI μ₂ μ₃ γ β α ^ 2) / sirBasicReproductionNumber μ₂ γ β := by rfl

/-- Endemic equilibrium $x^* = (S^*, I^*)$ of `sirPlanarField`. -/
noncomputable def sirEndemicEquilibrium (μ₂ μ₃ γ β α : ℝ) : ℝ × ℝ :=
  (sirEndemicS μ₂ μ₃ γ β α, sirEndemicI μ₂ μ₃ γ β α)

theorem sirEndemicEquilibrium_def (μ₂ μ₃ γ β α : ℝ) :
    sirEndemicEquilibrium μ₂ μ₃ γ β α = (sirEndemicS μ₂ μ₃ γ β α, sirEndemicI μ₂ μ₃ γ β α) := by
  rfl

@[simp, grind =] theorem sirEndemicEquilibrium_fst (μ₂ μ₃ γ β α : ℝ) :
    (sirEndemicEquilibrium μ₂ μ₃ γ β α).1 = sirEndemicS μ₂ μ₃ γ β α := by rfl

@[simp, grind =] theorem sirEndemicEquilibrium_snd (μ₂ μ₃ γ β α : ℝ) :
    (sirEndemicEquilibrium μ₂ μ₃ γ β α).2 = sirEndemicI μ₂ μ₃ γ β α := by rfl

end Papers.arxiv_2304_12864

end
