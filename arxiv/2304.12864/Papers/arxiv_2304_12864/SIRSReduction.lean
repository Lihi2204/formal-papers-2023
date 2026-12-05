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

public import Papers.arxiv_2304_12864.ModelReduction
public import Papers.arxiv_2304_12864.SimplexWellPosedness

/-!
# Three-Dimensional SIRS System, Recruitment Reduction, and SIR Isomorphism (`arXiv:2304.12864v1`)

Three-dimensional SIRS epidemic system with non-monotone incidence
$g(I) S = \frac{\beta S I}{1 + \alpha I^2}$, compartment-specific mortality rates
$\mu_1, \mu_2, \mu_3$, and immunity-loss rate $\rho$, together with balanced-recruitment
reduction, population conservation, planar projection/lifting, dimensionless rescaling, smoothness,
local Lipschitz regularity, and the exact parameter-shift isomorphism with the SIR system under
$\mu_3 \mapsto \mu_3 + \rho$.

## Main declarations

* **Three-dimensional SIRS system and recruitment reduction**: `sirsField3D`, `sirsField3D_def`,
  `sirsField3D_zero_rho`, `sirsBalancedField3D`, `sirsBalancedField3D_def`,
  `sirsField3D_eq_sirsBalancedField3D`, `sirsBalancedField3D_eq_sirBalancedField3D`,
  `sum_sirsBalancedField3D_eq_zero`,
  `sum_eq_const_of_isLocalForwardODESol_sirsBalancedField3D`,
  `sum_eq_const_of_isGlobalForwardODESol_sirsBalancedField3D`.
* **Planar SIRS reductions, parameter-shift identities, and regularity**:
  `sirsUnnormalizedPlanarField`, `sirsUnnormalizedPlanarField_def`,
  `sirsUnnormalizedPlanarField_eq_sirUnnormalizedPlanarField`,
  `isGlobalForwardODESol_sirsUnnormalizedPlanarField_of_sirsBalancedField3D`,
  `isGlobalForwardODESol_sirsBalancedField3D_of_sirsUnnormalizedPlanarField`,
  `sirsPlanarField`, `sirsPlanarField_def`, `sirsPlanarField_fst`, `sirsPlanarField_snd`,
  `sirsPlanarField_eq_sirPlanarField`, `sirsPlanarField_add_eq`,
  `isGlobalForwardODESol_sirsPlanarField_rescale_iff`, `contDiff_sirsPlanarField`,
  `locallyLipschitzOn_sirsPlanarField`.

## Source correspondence

* Source file: `Stability_Analysis_2023.tex` (`arXiv:2304.12864v1`).
* Section 1 (line 116) and Section 7 (lines 324–341): three-dimensional SIRS system `\eqref{SIRS}`,
  balanced-recruitment reduction `\eqref{reduitSIRS}`, and exact parameter-shift equivalence with
  `\eqref{b}` upon replacing $\mu_3$ by $\mu_3 + \rho$ (line 341).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_12864

open Filter Metric ODE Set Topology

/-! ### Three-Dimensional SIRS System, Recruitment Reduction, and Isomorphism with SIR -/

/-- Three-dimensional SIRS vector field on $\mathbb{R} \times \mathbb{R} \times \mathbb{R}$ with
constant recruitment $b$, differential mortality rates $\mu_1, \mu_2, \mu_3$, recovery rate
$\gamma$, non-monotone incidence $\frac{\beta S I}{1 + \alpha I^2}$, and immunity-loss rate
$\rho$. -/
noncomputable def sirsField3D (b μ₁ μ₂ μ₃ γ β α ρ : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (b - μ₁ * p.1 - β * p.1 * p.2.1 / (1 + α * p.2.1 ^ 2) + ρ * p.2.2,
   β * p.1 * p.2.1 / (1 + α * p.2.1 ^ 2) - (μ₂ + γ) * p.2.1,
   γ * p.2.1 - (μ₃ + ρ) * p.2.2)

theorem sirsField3D_def (b μ₁ μ₂ μ₃ γ β α ρ : ℝ) (p : ℝ × ℝ × ℝ) :
    sirsField3D b μ₁ μ₂ μ₃ γ β α ρ p =
      (b - μ₁ * p.1 - β * p.1 * p.2.1 / (1 + α * p.2.1 ^ 2) + ρ * p.2.2,
       β * p.1 * p.2.1 / (1 + α * p.2.1 ^ 2) - (μ₂ + γ) * p.2.1,
       γ * p.2.1 - (μ₃ + ρ) * p.2.2) := by rfl

/-- At zero immunity-loss rate $\rho = 0$, `sirsField3D` reduces to `sirField3D`. -/
@[simp, grind =] theorem sirsField3D_zero_rho (b μ₁ μ₂ μ₃ γ β α : ℝ) (p : ℝ × ℝ × ℝ) :
    sirsField3D b μ₁ μ₂ μ₃ γ β α 0 p = sirField3D b μ₁ μ₂ μ₃ γ β α p := by
  rw [sirsField3D_def, sirField3D_def]
  simp

/-- Three-dimensional SIRS vector field under balanced birth-mortality recruitment
$b = \mu_1 S + \mu_2 I + \mu_3 R$. -/
noncomputable def sirsBalancedField3D (μ₂ μ₃ γ β α ρ : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (-β * p.1 * p.2.1 / (1 + α * p.2.1 ^ 2) + μ₂ * p.2.1 + (μ₃ + ρ) * p.2.2,
   β * p.1 * p.2.1 / (1 + α * p.2.1 ^ 2) - (μ₂ + γ) * p.2.1,
   γ * p.2.1 - (μ₃ + ρ) * p.2.2)

theorem sirsBalancedField3D_def (μ₂ μ₃ γ β α ρ : ℝ) (p : ℝ × ℝ × ℝ) :
    sirsBalancedField3D μ₂ μ₃ γ β α ρ p =
      (-β * p.1 * p.2.1 / (1 + α * p.2.1 ^ 2) + μ₂ * p.2.1 + (μ₃ + ρ) * p.2.2,
       β * p.1 * p.2.1 / (1 + α * p.2.1 ^ 2) - (μ₂ + γ) * p.2.1,
       γ * p.2.1 - (μ₃ + ρ) * p.2.2) := by rfl

/-- Under balanced recruitment $b = \mu_1 S + \mu_2 I + \mu_3 R$, `sirsField3D` coincides with
`sirsBalancedField3D`. -/
theorem sirsField3D_eq_sirsBalancedField3D {b μ₁ μ₂ μ₃ γ β α ρ : ℝ} {p : ℝ × ℝ × ℝ}
    (hb : b = sirRecruitment μ₁ μ₂ μ₃ p.1 p.2.1 p.2.2) :
    sirsField3D b μ₁ μ₂ μ₃ γ β α ρ p = sirsBalancedField3D μ₂ μ₃ γ β α ρ p := by
  rw [hb, sirRecruitment_def, sirsField3D_def, sirsBalancedField3D_def]
  simp only [Prod.mk.injEq, and_true]
  ring

/-- Exact parameter-shift identity between the balanced three-dimensional SIRS and SIR vector
fields: `sirsBalancedField3D` coincides identically with `sirBalancedField3D` with recovered
mortality rate $\mu_3$ replaced by $\mu_3 + \rho$. -/
theorem sirsBalancedField3D_eq_sirBalancedField3D (μ₂ μ₃ γ β α ρ : ℝ) :
    sirsBalancedField3D μ₂ μ₃ γ β α ρ = sirBalancedField3D μ₂ (μ₃ + ρ) γ β α := by
  funext p
  rw [sirsBalancedField3D_def, sirBalancedField3D_def]

/-- Component sum of `sirsBalancedField3D` vanishes identically: $S' + I' + R' = 0$. -/
@[simp, grind =] theorem sum_sirsBalancedField3D_eq_zero (μ₂ μ₃ γ β α ρ : ℝ) (p : ℝ × ℝ × ℝ) :
    (sirsBalancedField3D μ₂ μ₃ γ β α ρ p).1 + (sirsBalancedField3D μ₂ μ₃ γ β α ρ p).2.1 +
      (sirsBalancedField3D μ₂ μ₃ γ β α ρ p).2.2 = 0 := by
  rw [sirsBalancedField3D_eq_sirBalancedField3D]
  exact sum_sirBalancedField3D_eq_zero μ₂ (μ₃ + ρ) γ β α p

/-- Conservation of total population $S(t) + I(t) + R(t) = S(0) + I(0) + R(0)$ along any local
forward solution of `sirsBalancedField3D`. -/
theorem sum_eq_const_of_isLocalForwardODESol_sirsBalancedField3D {μ₂ μ₃ γ β α ρ : ℝ}
    {Ω : Set (ℝ × ℝ × ℝ)} {x₀ : ℝ × ℝ × ℝ} {T : ℝ} {x : ℝ → ℝ × ℝ × ℝ}
    (hx : IsLocalForwardODESol (sirsBalancedField3D μ₂ μ₃ γ β α ρ) Ω x₀ T x)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    (x t).1 + (x t).2.1 + (x t).2.2 = (x 0).1 + (x 0).2.1 + (x 0).2.2 := by
  rw [sirsBalancedField3D_eq_sirBalancedField3D] at hx
  exact sum_eq_const_of_isLocalForwardODESol_sirBalancedField3D hx ht

/-- Conservation of total population $S(t) + I(t) + R(t) = S(0) + I(0) + R(0)$ along any global
forward solution of `sirsBalancedField3D`. -/
theorem sum_eq_const_of_isGlobalForwardODESol_sirsBalancedField3D {μ₂ μ₃ γ β α ρ : ℝ}
    {Ω : Set (ℝ × ℝ × ℝ)} {x₀ : ℝ × ℝ × ℝ} {x : ℝ → ℝ × ℝ × ℝ}
    (hx : IsGlobalForwardODESol (sirsBalancedField3D μ₂ μ₃ γ β α ρ) Ω x₀ x)
    {t : ℝ} (ht : 0 ≤ t) :
    (x t).1 + (x t).2.1 + (x t).2.2 = (x 0).1 + (x 0).2.1 + (x 0).2.2 := by
  rw [sirsBalancedField3D_eq_sirBalancedField3D] at hx
  exact sum_eq_const_of_isGlobalForwardODESol_sirBalancedField3D hx ht

/-- Unnormalized planar $(S, I)$ SIRS vector field obtained by substituting $R = N - S - I$ into
`sirsBalancedField3D`. -/
noncomputable def sirsUnnormalizedPlanarField (N μ₂ μ₃ γ β α ρ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (-β * p.1 * p.2 / (1 + α * p.2 ^ 2) + μ₂ * p.2 + (μ₃ + ρ) * (N - p.1 - p.2),
   β * p.1 * p.2 / (1 + α * p.2 ^ 2) - (μ₂ + γ) * p.2)

theorem sirsUnnormalizedPlanarField_def (N μ₂ μ₃ γ β α ρ : ℝ) (p : ℝ × ℝ) :
    sirsUnnormalizedPlanarField N μ₂ μ₃ γ β α ρ p =
      (-β * p.1 * p.2 / (1 + α * p.2 ^ 2) + μ₂ * p.2 + (μ₃ + ρ) * (N - p.1 - p.2),
       β * p.1 * p.2 / (1 + α * p.2 ^ 2) - (μ₂ + γ) * p.2) := by rfl

/-- Parameter-shift identity between `sirsUnnormalizedPlanarField` and
`sirUnnormalizedPlanarField` with $\mu_3$ replaced by $\mu_3 + \rho$. -/
theorem sirsUnnormalizedPlanarField_eq_sirUnnormalizedPlanarField (N μ₂ μ₃ γ β α ρ : ℝ) :
    sirsUnnormalizedPlanarField N μ₂ μ₃ γ β α ρ =
      sirUnnormalizedPlanarField N μ₂ (μ₃ + ρ) γ β α := by
  funext p
  rw [sirsUnnormalizedPlanarField_def, sirUnnormalizedPlanarField_def]

/-- Projecting any global forward solution of `sirsBalancedField3D` with initial total population
$S_0 + I_0 + R_0 = N$ onto $(S, I)$ yields a global forward solution of
`sirsUnnormalizedPlanarField N`. -/
theorem isGlobalForwardODESol_sirsUnnormalizedPlanarField_of_sirsBalancedField3D
    {N μ₂ μ₃ γ β α ρ : ℝ} {x₀ : ℝ × ℝ × ℝ} {x : ℝ → ℝ × ℝ × ℝ}
    (hx : IsGlobalForwardODESol (sirsBalancedField3D μ₂ μ₃ γ β α ρ) univ x₀ x)
    (hN : x₀.1 + x₀.2.1 + x₀.2.2 = N) :
    IsGlobalForwardODESol (sirsUnnormalizedPlanarField N μ₂ μ₃ γ β α ρ) univ
      (x₀.1, x₀.2.1) (fun t ↦ ((x t).1, (x t).2.1)) := by
  rw [sirsBalancedField3D_eq_sirBalancedField3D] at hx
  rw [sirsUnnormalizedPlanarField_eq_sirUnnormalizedPlanarField]
  exact isGlobalForwardODESol_sirUnnormalizedPlanarField_of_sirBalancedField3D hx hN

/-- Lifting any global forward solution $(S(t), I(t))$ of `sirsUnnormalizedPlanarField N` via
$R(t) := N - S(t) - I(t)$ yields a global forward solution of `sirsBalancedField3D` on the
constant-population hyperplane $\{p \mid p_1 + p_{2,1} + p_{2,2} = N\}$. -/
theorem isGlobalForwardODESol_sirsBalancedField3D_of_sirsUnnormalizedPlanarField
    {N μ₂ μ₃ γ β α ρ : ℝ} {y₀ : ℝ × ℝ} {y : ℝ → ℝ × ℝ}
    (hy : IsGlobalForwardODESol (sirsUnnormalizedPlanarField N μ₂ μ₃ γ β α ρ) univ y₀ y) :
    IsGlobalForwardODESol (sirsBalancedField3D μ₂ μ₃ γ β α ρ)
      {p : ℝ × ℝ × ℝ | p.1 + p.2.1 + p.2.2 = N}
      (y₀.1, y₀.2, N - y₀.1 - y₀.2)
      (fun t ↦ ((y t).1, (y t).2, N - (y t).1 - (y t).2)) := by
  rw [sirsUnnormalizedPlanarField_eq_sirUnnormalizedPlanarField] at hy
  rw [sirsBalancedField3D_eq_sirBalancedField3D]
  exact isGlobalForwardODESol_sirBalancedField3D_of_sirUnnormalizedPlanarField hy

/-- Dimensionless planar SIRS vector field on $\mathbb{R} \times \mathbb{R}$ obtained after
normalizing $(S, I)$ by total population $N$:
$S' = (\mu_3 + \rho) + (\mu_2 - (\mu_3 + \rho)) I - (\mu_3 + \rho) S -
\frac{\beta S I}{1 + \alpha I^2}$,
$I' = \frac{\beta S I}{1 + \alpha I^2} - (\mu_2 + \gamma) I$. -/
noncomputable def sirsPlanarField (μ₂ μ₃ γ β α ρ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  ((μ₃ + ρ) + (μ₂ - (μ₃ + ρ)) * p.2 - (μ₃ + ρ) * p.1 - β * p.1 * p.2 / (1 + α * p.2 ^ 2),
   β * p.1 * p.2 / (1 + α * p.2 ^ 2) - (μ₂ + γ) * p.2)

theorem sirsPlanarField_def (μ₂ μ₃ γ β α ρ : ℝ) (p : ℝ × ℝ) :
    sirsPlanarField μ₂ μ₃ γ β α ρ p =
      ((μ₃ + ρ) + (μ₂ - (μ₃ + ρ)) * p.2 - (μ₃ + ρ) * p.1 - β * p.1 * p.2 / (1 + α * p.2 ^ 2),
       β * p.1 * p.2 / (1 + α * p.2 ^ 2) - (μ₂ + γ) * p.2) := by rfl

@[simp, grind =] theorem sirsPlanarField_fst (μ₂ μ₃ γ β α ρ : ℝ) (p : ℝ × ℝ) :
    (sirsPlanarField μ₂ μ₃ γ β α ρ p).1 =
      (μ₃ + ρ) + (μ₂ - (μ₃ + ρ)) * p.2 - (μ₃ + ρ) * p.1 -
        β * p.1 * p.2 / (1 + α * p.2 ^ 2) := by rfl

@[simp, grind =] theorem sirsPlanarField_snd (μ₂ μ₃ γ β α ρ : ℝ) (p : ℝ × ℝ) :
    (sirsPlanarField μ₂ μ₃ γ β α ρ p).2 =
      β * p.1 * p.2 / (1 + α * p.2 ^ 2) - (μ₂ + γ) * p.2 := by rfl

/-- Exact parameter-shift identity between the normalized planar SIRS and SIR vector fields:
`sirsPlanarField` coincides identically with `sirPlanarField` with $\mu_3$ replaced by
$\mu_3 + \rho$. -/
theorem sirsPlanarField_eq_sirPlanarField (μ₂ μ₃ γ β α ρ : ℝ) :
    sirsPlanarField μ₂ μ₃ γ β α ρ = sirPlanarField μ₂ (μ₃ + ρ) γ β α := by
  funext p
  rw [sirsPlanarField_def, sirPlanarField_def]

/-- Sum of the components of `sirsPlanarField`:
$S' + I' = (\mu_3 + \rho)(1 - S) - (\mu_3 + \rho + \gamma) I$. -/
theorem sirsPlanarField_add_eq (μ₂ μ₃ γ β α ρ : ℝ) (p : ℝ × ℝ) :
    (sirsPlanarField μ₂ μ₃ γ β α ρ p).1 + (sirsPlanarField μ₂ μ₃ γ β α ρ p).2 =
      (μ₃ + ρ) * (1 - p.1) - (μ₃ + ρ + γ) * p.2 := by
  rw [sirsPlanarField_fst, sirsPlanarField_snd]
  ring

/-- Dimensionless rescaling equivalence ($N > 0$): $(S(t) / N, I(t) / N)$ is a global forward
solution of `sirsPlanarField μ₂ μ₃ γ (N * β) (N ^ 2 * α) ρ` if and only if $(S(t), I(t))$ is a
global forward solution of `sirsUnnormalizedPlanarField N μ₂ μ₃ γ β α ρ`. -/
theorem isGlobalForwardODESol_sirsPlanarField_rescale_iff {N μ₂ μ₃ γ β α ρ : ℝ} (hN : 0 < N)
    {y₀ : ℝ × ℝ} {y : ℝ → ℝ × ℝ} :
    IsGlobalForwardODESol (sirsPlanarField μ₂ μ₃ γ (N * β) (N ^ 2 * α) ρ) univ
      (y₀.1 / N, y₀.2 / N) (fun t ↦ ((y t).1 / N, (y t).2 / N)) ↔
      IsGlobalForwardODESol (sirsUnnormalizedPlanarField N μ₂ μ₃ γ β α ρ) univ y₀ y := by
  rw [sirsPlanarField_eq_sirPlanarField,
    sirsUnnormalizedPlanarField_eq_sirUnnormalizedPlanarField]
  exact isGlobalForwardODESol_sirPlanarField_rescale_iff hN

/-- For $\alpha > 0$, `sirsPlanarField` is $C^\infty$ (`ContDiff ℝ ⊤`) on
$\mathbb{R} \times \mathbb{R}$. -/
theorem contDiff_sirsPlanarField {μ₂ μ₃ γ β α ρ : ℝ} (hα : 0 < α) :
    ContDiff ℝ ⊤ (sirsPlanarField μ₂ μ₃ γ β α ρ) := by
  rw [sirsPlanarField_eq_sirPlanarField]
  exact contDiff_sirPlanarField hα

/-- For $\alpha > 0$, `sirsPlanarField` is locally Lipschitz on all of
$\mathbb{R} \times \mathbb{R}$. -/
theorem locallyLipschitzOn_sirsPlanarField {μ₂ μ₃ γ β α ρ : ℝ} (hα : 0 < α) :
    LocallyLipschitzOn univ (sirsPlanarField μ₂ μ₃ γ β α ρ) := by
  rw [sirsPlanarField_eq_sirPlanarField]
  exact locallyLipschitzOn_sirPlanarField hα

end Papers.arxiv_2304_12864

end
