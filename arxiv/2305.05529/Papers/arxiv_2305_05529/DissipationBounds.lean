module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lezhi Tan, Jianfeng Lu, "Accelerate
   Langevin Sampling with Birth-Death Process and Exploration Component", arXiv:2305.05529 (v2),
   https://arxiv.org/abs/2305.05529. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_05529.ContinuousPDE
public import TauCeti.Analysis.InnerProductSpace.Laplacian.LocalExtr

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Prod

/-!
# $\chi^2$-Dissipation Inequalities, Minimum-Ratio Bounds, and Calculus Lemmas

This module formalizes under standard Lean axioms the step-by-step $\chi^2$-dissipation estimates
and minimum-ratio differential inequalities from Section 3.2 of
`BDEC.tex` (`arXiv:2305.05529v1`) on `EuclideanSpace ℝ (Fin d)`:

1. **Langevin Dirichlet nonpositivity and Birth–Death Cauchy–Schwarz bound**:
   `langevin_dirichlet_term_nonpos`, `birthDeath_cubic_eq_centered_sq`,
   `birthDeath_cauchy_schwarz`, `birthDeath_cross_integral_eq`, `birthDeath_aux_integral_eq`,
   `zero_le_chiSqDivergence_add_one_sub_inv_explorationRate_of_integrableOn`,
   `birthDeath_aux_integral_le`, and `birthDeath_dissipation_le`.
2. **Metropolis–Hastings symmetrization and variance dissipation**:
   `mh_double_integral_symmetrization`, `double_integral_sq_sub_eq_two_mul_chiSqDivergence`,
   `mh_dissipation_le_neg_two_mul_chiSqDivergence`, and `mh_dissipation_le`.
3. **Minimum-ratio PDE lower bound, envelope differentiation, Grönwall and logistic bounds**:
   `bdecRelativeRHS_at_minimizer_ge`, `bdecRelativeRHS_at_minimizer_ge_of_tau2_eq_zero`,
   `bdecRelativeRHS_at_minimizer_ge_logistic`,
   `bdecRelativeRHS_at_minimizer_ge_of_tau2_eq_zero_logistic`,
   `hasDerivAt_eq_of_eq_of_le_nhds`, `eucGrad_eq_zero_of_isMinOn_isOpen`,
   `eucLaplacian_nonneg_of_isMinOn_isOpen`, `min_ratio_lower_bound_of_hasDerivAt_ge`,
   `min_ratio_lower_bound_of_deriv_ge`, and `min_ratio_logistic_lower_bound_of_deriv_ge`.

## Source correspondence

Corresponds to Section 3.2 (`\label{proof4.1}`, Eqs. (14)–(19), lines 500–586) of
`BDEC.tex`.
-/

public section

noncomputable section

open Filter Function InnerProductSpace Laplacian MeasureTheory Metric ProbabilityTheory Set
open TauCeti Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2305_05529

local notation:max "Euc" d:max => EuclideanSpace ℝ (Fin d)

variable {d : ℕ}

/-! ### 1. Langevin Dirichlet Term and Birth–Death Dissipation Bounds -/

section BirthDeathDissipation

/-- First dissipation term bound: $-2 \int_{\Omega_t} \pi(x) \|\nabla g_t(x)\|^2\,dx \le 0$. -/
theorem langevin_dirichlet_term_nonpos {Ω_t : Set (Euc d)} {π g : Euc d → ℝ}
    (hΩ_t : MeasurableSet Ω_t) (hπ : ∀ x ∈ Ω_t, 0 ≤ π x) :
    -2 * ∫ x in Ω_t, π x * ‖eucGrad g x‖ ^ 2 ∂volume ≤ 0 := by
  have h0 : 0 ≤ ∫ x in Ω_t, π x * ‖eucGrad g x‖ ^ 2 ∂volume :=
    setIntegral_nonneg hΩ_t fun x hx ↦ mul_nonneg (hπ x hx) (sq_nonneg _)
  linarith

/-- Birth–Death cubic centering identity:
$\int_{\Omega_t} (g - \bar{g}) g^2 \pi\,dx = \int_{\Omega_t} (g - \bar{g})^2 g \pi\,dx$. -/
theorem birthDeath_cubic_eq_centered_sq {Ω_t : Set (Euc d)} {π g : Euc d → ℝ}
    (hg1_int : IntegrableOn (fun x ↦ g x * π x) Ω_t volume)
    (hg2_int : IntegrableOn (fun x ↦ (g x) ^ 2 * π x) Ω_t volume)
    (hg3_int : IntegrableOn
      (fun x ↦ (g x - meanRelativeDensitySq Ω_t π g) * (g x) ^ 2 * π x) Ω_t volume)
    (hmass : ∫ x in Ω_t, g x * π x ∂volume = 1) :
    ∫ x in Ω_t, (g x - meanRelativeDensitySq Ω_t π g) * (g x) ^ 2 * π x ∂volume =
      ∫ x in Ω_t, (g x - meanRelativeDensitySq Ω_t π g) ^ 2 * g x * π x ∂volume := by
  set c := meanRelativeDensitySq Ω_t π g
  have hdecomp : (fun x ↦ (g x - c) ^ 2 * g x * π x) =
      fun x ↦ (g x - c) * (g x) ^ 2 * π x - (c * ((g x) ^ 2 * π x) - c ^ 2 * (g x * π x)) := by
    ext x; ring
  have hsub_int : IntegrableOn (fun x ↦ c * ((g x) ^ 2 * π x) - c ^ 2 * (g x * π x)) Ω_t volume :=
    (hg2_int.const_mul c).sub (hg1_int.const_mul (c ^ 2))
  have hzero : ∫ x in Ω_t, (c * ((g x) ^ 2 * π x) - c ^ 2 * (g x * π x)) ∂volume = 0 := by
    rw [integral_sub (hg2_int.const_mul c) (hg1_int.const_mul (c ^ 2)), integral_const_mul,
      integral_const_mul, hmass, ← meanRelativeDensitySq_def]
    change c * c - c ^ 2 * 1 = 0; ring
  rw [hdecomp, integral_sub hg3_int hsub_int, hzero, sub_zero]

/-- Birth–Death Cauchy–Schwarz inequality on $\Omega_t$. -/
theorem birthDeath_cauchy_schwarz {Ω_t : Set (Euc d)} {π ρ g : Euc d → ℝ}
    (hΩ_t : MeasurableSet Ω_t) (hρ_eq : ∀ x ∈ Ω_t, ρ x = g x * π x)
    (hρ_pos : ∀ x ∈ Ω_t, 0 < ρ x)
    (hu_lp : MemLp (fun x ↦ (g x - meanRelativeDensitySq Ω_t π g) * Real.sqrt (ρ x)) 2
      (volume.restrict Ω_t))
    (hv_lp : MemLp (fun x ↦ (ρ x - π x / explorationRate Ω_t π) / Real.sqrt (ρ x)) 2
      (volume.restrict Ω_t)) :
    (∫ x in Ω_t, (g x - meanRelativeDensitySq Ω_t π g) *
        (ρ x - π x / explorationRate Ω_t π) ∂volume) ^ 2 ≤
      (∫ x in Ω_t, (g x - meanRelativeDensitySq Ω_t π g) ^ 2 * g x * π x ∂volume) *
        ∫ x in Ω_t, (ρ x - π x / explorationRate Ω_t π) ^ 2 / ρ x ∂volume := by
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hu_lp hv_lp
  have hmul : ∫ x in Ω_t, ((g x - meanRelativeDensitySq Ω_t π g) * Real.sqrt (ρ x)) *
      ((ρ x - π x / explorationRate Ω_t π) / Real.sqrt (ρ x)) ∂volume =
      ∫ x in Ω_t, (g x - meanRelativeDensitySq Ω_t π g) *
        (ρ x - π x / explorationRate Ω_t π) ∂volume := by
    refine setIntegral_congr_fun hΩ_t fun x hx ↦ ?_
    have hne : Real.sqrt (ρ x) ≠ 0 := (Real.sqrt_pos.mpr (hρ_pos x hx)).ne'
    field_simp [hne]
  have hu2 : ∫ x in Ω_t, ((g x - meanRelativeDensitySq Ω_t π g) * Real.sqrt (ρ x)) ^ 2 ∂volume =
      ∫ x in Ω_t, (g x - meanRelativeDensitySq Ω_t π g) ^ 2 * g x * π x ∂volume :=
    setIntegral_congr_fun hΩ_t fun x hx ↦ by
      rw [mul_pow, Real.sq_sqrt (hρ_pos x hx).le, hρ_eq x hx]; ring
  have hv2 : ∫ x in Ω_t, ((ρ x - π x / explorationRate Ω_t π) / Real.sqrt (ρ x)) ^ 2 ∂volume =
      ∫ x in Ω_t, (ρ x - π x / explorationRate Ω_t π) ^ 2 / ρ x ∂volume :=
    setIntegral_congr_fun hΩ_t fun x hx ↦ by rw [div_pow, Real.sq_sqrt (hρ_pos x hx).le]
  rw [hmul, hu2, hv2] at hcs; exact hcs

/-- Birth–Death cross-integral identity:
$\int_{\Omega_t} (g - \bar{g})(\rho - \pi / Z_t)\,dx = D_t + 1 - 1 / Z_t$. -/
theorem birthDeath_cross_integral_eq {Ω_t : Set (Euc d)} {π ρ g : Euc d → ℝ}
    (hΩ_t : MeasurableSet Ω_t) (hπ_ne : ∀ x ∈ Ω_t, π x ≠ 0)
    (hρ_eq : ∀ x ∈ Ω_t, ρ x = g x * π x) (hπ_int : IntegrableOn π Ω_t volume)
    (hg1_int : IntegrableOn (fun x ↦ g x * π x) Ω_t volume)
    (hg2_int : IntegrableOn (fun x ↦ (g x) ^ 2 * π x) Ω_t volume)
    (hmass : ∫ x in Ω_t, g x * π x ∂volume = 1) (hZ : explorationRate Ω_t π ≠ 0) :
    ∫ x in Ω_t, (g x - meanRelativeDensitySq Ω_t π g) *
        (ρ x - π x / explorationRate Ω_t π) ∂volume =
      chiSqDivergence Ω_t π ρ + 1 - 1 / explorationRate Ω_t π := by
  set c := meanRelativeDensitySq Ω_t π g
  set Z := explorationRate Ω_t π
  have hcongr : ∫ x in Ω_t, (g x - c) * (ρ x - π x / Z) ∂volume =
      ∫ x in Ω_t, (((g x) ^ 2 * π x - c * (g x * π x)) -
        ((1 / Z) * (g x * π x) - (c / Z) * π x)) ∂volume :=
    setIntegral_congr_fun hΩ_t fun x hx ↦ by rw [hρ_eq x hx]; ring
  have hint1 : IntegrableOn (fun x ↦ (g x) ^ 2 * π x - c * (g x * π x)) Ω_t volume :=
    hg2_int.sub (hg1_int.const_mul c)
  have hint2 : IntegrableOn (fun x ↦ (1 / Z) * (g x * π x) - (c / Z) * π x) Ω_t volume :=
    (hg1_int.const_mul (1 / Z)).sub (hπ_int.const_mul (c / Z))
  rw [hcongr, integral_sub hint1 hint2, integral_sub hg2_int (hg1_int.const_mul c),
    integral_sub (hg1_int.const_mul (1 / Z)) (hπ_int.const_mul (c / Z)), integral_const_mul,
    integral_const_mul, integral_const_mul, hmass, ← meanRelativeDensitySq_def,
    ← explorationRate_def, chiSqDivergence_of_eq_mul_pi hΩ_t hπ_ne hρ_eq]
  change (c - c * 1) - (1 / Z * 1 - c / Z * Z) = c - 1 + 1 - 1 / Z
  rw [div_mul_cancel₀ c hZ]; ring

/-- Auxiliary Birth–Death second-moment identity:
$\int_{\Omega_t} \frac{(\rho - \pi / Z_t)^2}{\pi}\,dx = D_t + 1 - 1 / Z_t$. -/
theorem birthDeath_aux_integral_eq {Ω_t : Set (Euc d)} {π ρ : Euc d → ℝ}
    (hΩ_t : MeasurableSet Ω_t) (hπ_ne : ∀ x ∈ Ω_t, π x ≠ 0)
    (hπ_int : IntegrableOn π Ω_t volume) (hρ_int : IntegrableOn ρ Ω_t volume)
    (hρ2_int : IntegrableOn (fun x ↦ (ρ x) ^ 2 / π x) Ω_t volume)
    (hρ_mass : ∫ x in Ω_t, ρ x ∂volume = 1) (hZ : explorationRate Ω_t π ≠ 0) :
    ∫ x in Ω_t, (ρ x - π x / explorationRate Ω_t π) ^ 2 / π x ∂volume =
      chiSqDivergence Ω_t π ρ + 1 - 1 / explorationRate Ω_t π := by
  set Z := explorationRate Ω_t π
  have hcongr : ∫ x in Ω_t, (ρ x - π x / Z) ^ 2 / π x ∂volume =
      ∫ x in Ω_t, (((ρ x) ^ 2 / π x - (2 / Z) * ρ x) + (1 / Z ^ 2) * π x) ∂volume := by
    refine setIntegral_congr_fun hΩ_t fun x hx ↦ ?_
    have hne := hπ_ne x hx; field_simp [hne]; ring
  have hint1 : IntegrableOn (fun x ↦ (ρ x) ^ 2 / π x - (2 / Z) * ρ x) Ω_t volume :=
    hρ2_int.sub (hρ_int.const_mul (2 / Z))
  rw [hcongr, integral_add hint1 (hπ_int.const_mul (1 / Z ^ 2)),
    integral_sub hρ2_int (hρ_int.const_mul (2 / Z)), integral_const_mul, integral_const_mul,
    hρ_mass, ← chiSqDivergence_add_one, ← explorationRate_def]
  change (chiSqDivergence Ω_t π ρ + 1 - (2 / Z) * 1) + (1 / Z ^ 2) * Z =
    chiSqDivergence Ω_t π ρ + 1 - 1 / Z
  field_simp [hZ]; ring

/-- Nonnegativity of $D_t + 1 - 1 / Z_t \ge 0$ directly from `birthDeath_aux_integral_eq`. -/
theorem zero_le_chiSqDivergence_add_one_sub_inv_explorationRate_of_integrableOn
    {Ω_t : Set (Euc d)} {π ρ : Euc d → ℝ} (hΩ_t : MeasurableSet Ω_t)
    (hπ_pos : ∀ x ∈ Ω_t, 0 < π x) (hπ_int : IntegrableOn π Ω_t volume)
    (hρ_int : IntegrableOn ρ Ω_t volume)
    (hρ2_int : IntegrableOn (fun x ↦ (ρ x) ^ 2 / π x) Ω_t volume)
    (hρ_mass : ∫ x in Ω_t, ρ x ∂volume = 1) (hZ : explorationRate Ω_t π ≠ 0) :
    0 ≤ chiSqDivergence Ω_t π ρ + 1 - 1 / explorationRate Ω_t π := by
  rw [← birthDeath_aux_integral_eq hΩ_t (fun x hx ↦ (hπ_pos x hx).ne') hπ_int hρ_int hρ2_int
    hρ_mass hZ]
  exact setIntegral_nonneg hΩ_t fun x hx ↦ div_nonneg (sq_nonneg _) (hπ_pos x hx).le

/-- Auxiliary Birth–Death weighted variance bound:
$\int_{\Omega_t} \frac{(\rho - \pi / Z_t)^2}{\rho}\,dx \le \frac{1}{G_t}(D_t + 1 - 1 / Z_t)$. -/
theorem birthDeath_aux_integral_le {Ω_t : Set (Euc d)} {π ρ : Euc d → ℝ} {G_t : ℝ}
    (hΩ_t : MeasurableSet Ω_t) (hG_pos : 0 < G_t) (hπ_pos : ∀ x ∈ Ω_t, 0 < π x)
    (hG_le : ∀ x ∈ Ω_t, G_t * π x ≤ ρ x) (hπ_int : IntegrableOn π Ω_t volume)
    (hρ_int : IntegrableOn ρ Ω_t volume)
    (hρ2_int : IntegrableOn (fun x ↦ (ρ x) ^ 2 / π x) Ω_t volume)
    (haux_int : IntegrableOn (fun x ↦ (ρ x - π x / explorationRate Ω_t π) ^ 2 / ρ x) Ω_t volume)
    (hρ_mass : ∫ x in Ω_t, ρ x ∂volume = 1) (hZ : explorationRate Ω_t π ≠ 0) :
    ∫ x in Ω_t, (ρ x - π x / explorationRate Ω_t π) ^ 2 / ρ x ∂volume ≤
      (1 / G_t) * (chiSqDivergence Ω_t π ρ + 1 - 1 / explorationRate Ω_t π) := by
  set Z := explorationRate Ω_t π
  have hπ_ne : ∀ x ∈ Ω_t, π x ≠ 0 := fun x hx ↦ (hπ_pos x hx).ne'
  rw [← birthDeath_aux_integral_eq hΩ_t hπ_ne hπ_int hρ_int hρ2_int hρ_mass hZ,
    ← integral_const_mul]
  have hpi_div_int : IntegrableOn (fun x ↦ (ρ x - π x / Z) ^ 2 / π x) Ω_t volume := by
    have hcongr : EqOn (fun x ↦ (((ρ x) ^ 2 / π x - (2 / Z) * ρ x) + (1 / Z ^ 2) * π x))
        (fun x ↦ (ρ x - π x / Z) ^ 2 / π x) Ω_t := fun x hx ↦ by
      have hne := hπ_ne x hx; dsimp only; field_simp [hne]; ring
    exact ((hρ2_int.sub (hρ_int.const_mul (2 / Z))).add (hπ_int.const_mul (1 / Z ^ 2))).congr_fun
      hcongr hΩ_t
  refine setIntegral_mono_on haux_int (hpi_div_int.const_mul (1 / G_t)) hΩ_t fun x hx ↦ ?_
  have hGπ_pos : 0 < G_t * π x := mul_pos hG_pos (hπ_pos x hx)
  calc (ρ x - π x / Z) ^ 2 / ρ x
      ≤ (ρ x - π x / Z) ^ 2 / (G_t * π x) :=
          div_le_div_of_nonneg_left (sq_nonneg _) hGπ_pos (hG_le x hx)
    _ = (1 / G_t) * ((ρ x - π x / Z) ^ 2 / π x) := by ring

/-- Second dissipation term bound (Birth–Death dissipation inequality, Eq. (15)):
$-2 \tau_1 \int_{\Omega_t} (g_t - \bar{g}_t) g_t^2 \pi\,dx
\le -2 \tau_1 G_t (D_t + 1 - 1 / Z_t)$. -/
theorem birthDeath_dissipation_le {Ω_t : Set (Euc d)} {π ρ g : Euc d → ℝ} {τ₁ G_t : ℝ}
    (hΩ_t : MeasurableSet Ω_t) (hτ₁ : 0 ≤ τ₁) (hG_nonneg : 0 ≤ G_t)
    (hπ_pos : ∀ x ∈ Ω_t, 0 < π x) (hρ_eq : ∀ x ∈ Ω_t, ρ x = g x * π x)
    (hG_le : ∀ x ∈ Ω_t, G_t ≤ g x) (hπ_int : IntegrableOn π Ω_t volume)
    (hg1_int : IntegrableOn (fun x ↦ g x * π x) Ω_t volume)
    (hg2_int : IntegrableOn (fun x ↦ (g x) ^ 2 * π x) Ω_t volume)
    (hg3_int : IntegrableOn
      (fun x ↦ (g x - meanRelativeDensitySq Ω_t π g) * (g x) ^ 2 * π x) Ω_t volume)
    (hmass : ∫ x in Ω_t, g x * π x ∂volume = 1) (hZ_pos : 0 < explorationRate Ω_t π) :
    -2 * τ₁ * ∫ x in Ω_t, (g x - meanRelativeDensitySq Ω_t π g) * (g x) ^ 2 * π x ∂volume ≤
      -2 * τ₁ * G_t * (chiSqDivergence Ω_t π ρ + 1 - 1 / explorationRate Ω_t π) := by
  rw [birthDeath_cubic_eq_centered_sq hg1_int hg2_int hg3_int hmass]
  set c := meanRelativeDensitySq Ω_t π g
  set Z := explorationRate Ω_t π
  have hπ_ne : ∀ x ∈ Ω_t, π x ≠ 0 := fun x hx ↦ (hπ_pos x hx).ne'
  have hint1 : IntegrableOn (fun x ↦ (g x) ^ 2 * π x - 2 * c * (g x * π x)) Ω_t volume :=
    hg2_int.sub (hg1_int.const_mul (2 * c))
  have hc_sq_int : IntegrableOn (fun x ↦ (g x - c) ^ 2 * π x) Ω_t volume := by
    have heq : (fun x ↦ (g x - c) ^ 2 * π x) =
        fun x ↦ ((g x) ^ 2 * π x - 2 * c * (g x * π x)) + c ^ 2 * π x := by ext x; ring
    rw [heq]; exact hint1.add (hπ_int.const_mul (c ^ 2))
  have hc_sq_val : ∫ x in Ω_t, (g x - c) ^ 2 * π x ∂volume =
      (chiSqDivergence Ω_t π ρ + 1 - 1 / Z) + Z * (c - 1 / Z) ^ 2 := by
    have heq : (fun x ↦ (g x - c) ^ 2 * π x) =
        fun x ↦ ((g x) ^ 2 * π x - (2 * c) * (g x * π x)) + c ^ 2 * π x := by ext x; ring
    rw [heq, integral_add hint1 (hπ_int.const_mul (c ^ 2)),
      integral_sub hg2_int (hg1_int.const_mul (2 * c)), integral_const_mul, integral_const_mul,
      hmass, ← meanRelativeDensitySq_def, ← explorationRate_def,
      chiSqDivergence_of_eq_mul_pi hΩ_t hπ_ne hρ_eq]
    change (c - 2 * c * 1) + c ^ 2 * Z = (c - 1 + 1 - 1 / Z) + Z * (c - 1 / Z) ^ 2
    have hZ_ne : Z ≠ 0 := hZ_pos.ne'; field_simp [hZ_ne]; ring
  have hc_sq_ge : chiSqDivergence Ω_t π ρ + 1 - 1 / Z ≤
      ∫ x in Ω_t, (g x - c) ^ 2 * π x ∂volume := by
    rw [hc_sq_val]
    have hnonneg : 0 ≤ Z * (c - 1 / Z) ^ 2 := mul_nonneg hZ_pos.le (sq_nonneg _)
    linarith
  have hg3_cent_int : IntegrableOn (fun x ↦ (g x - c) ^ 2 * g x * π x) Ω_t volume := by
    have hdecomp : (fun x ↦ (g x - c) ^ 2 * g x * π x) =
        fun x ↦ (g x - c) * (g x) ^ 2 * π x - (c * ((g x) ^ 2 * π x) - c ^ 2 * (g x * π x)) := by
      ext x; ring
    rw [hdecomp]; exact hg3_int.sub ((hg2_int.const_mul c).sub (hg1_int.const_mul (c ^ 2)))
  have hmono : G_t * ∫ x in Ω_t, (g x - c) ^ 2 * π x ∂volume ≤
      ∫ x in Ω_t, (g x - c) ^ 2 * g x * π x ∂volume := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on (hc_sq_int.const_mul G_t) hg3_cent_int hΩ_t fun x hx ↦ ?_
    calc G_t * ((g x - c) ^ 2 * π x)
        = (g x - c) ^ 2 * G_t * π x := by ring
      _ ≤ (g x - c) ^ 2 * g x * π x :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hG_le x hx) (sq_nonneg _))
            (hπ_pos x hx).le
  have hcomb : G_t * (chiSqDivergence Ω_t π ρ + 1 - 1 / Z) ≤
      ∫ x in Ω_t, (g x - c) ^ 2 * g x * π x ∂volume :=
    (mul_le_mul_of_nonneg_left hc_sq_ge hG_nonneg).trans hmono
  nlinarith

end BirthDeathDissipation

/-! ### 2. Metropolis–Hastings Symmetrization and Variance Dissipation -/

section MHDissipation

/-- Metropolis–Hastings double-integral symmetrization identity (Eq. (16)). -/
theorem mh_double_integral_symmetrization {Ω : Set (Euc d)} {π g gHat : Euc d → ℝ}
    (hF : Integrable (uncurry fun x y ↦
      min (gHat x) (gHat y) * (g y - g x) * g x * π x * π y)
      ((volume.restrict Ω).prod (volume.restrict Ω))) :
    2 * ∫ x in Ω, ∫ y in Ω,
        min (gHat x) (gHat y) * (g y - g x) * g x * π x * π y ∂volume ∂volume =
      -∫ x in Ω, ∫ y in Ω,
        min (gHat x) (gHat y) * (g y - g x) ^ 2 * π x * π y ∂volume ∂volume := by
  set μ := volume.restrict Ω
  set F : Euc d → Euc d → ℝ := fun x y ↦ min (gHat x) (gHat y) * (g y - g x) * g x * π x * π y
  have hswap : ∫ x, ∫ y, F x y ∂μ ∂μ = ∫ x, ∫ y, F y x ∂μ ∂μ := integral_integral_swap hF
  have htwo : 2 * ∫ x, ∫ y, F x y ∂μ ∂μ = (∫ x, ∫ y, F x y ∂μ ∂μ) + ∫ x, ∫ y, F y x ∂μ ∂μ := by
    rw [← hswap]; ring
  have hleft : Integrable (fun x ↦ ∫ y, F x y ∂μ) μ := hF.integral_prod_left
  have hright : Integrable (fun x ↦ ∫ y, F y x ∂μ) μ := hF.swap.integral_prod_left
  rw [htwo, ← integral_add hleft hright]
  have hcongr : ∫ x, ((∫ y, F x y ∂μ) + ∫ y, F y x ∂μ) ∂μ =
      ∫ x, (-∫ y, min (gHat x) (gHat y) * (g y - g x) ^ 2 * π x * π y ∂μ) ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [hF.prod_right_ae, hF.swap.prod_right_ae] with x hx1 hx2
    have hx1' : Integrable (fun y ↦ F x y) μ := hx1
    have hx2' : Integrable (fun y ↦ F y x) μ := hx2
    rw [← integral_add hx1' hx2', ← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only [F]; rw [min_comm (gHat y) (gHat x)]; ring
  rw [hcongr, integral_neg]

private lemma setIntegral_sq_sub_mul_pi_eq {Ω : Set (Euc d)} {π g : Euc d → ℝ}
    (hπ_int : IntegrableOn π Ω volume)
    (hg1_int : IntegrableOn (fun x ↦ g x * π x) Ω volume)
    (hg2_int : IntegrableOn (fun x ↦ (g x) ^ 2 * π x) Ω volume)
    (hπ_mass : ∫ x in Ω, π x ∂volume = 1)
    (hg1_mass : ∫ x in Ω, g x * π x ∂volume = 1) (x : Euc d) :
    ∫ y in Ω, (g y - g x) ^ 2 * π x * π y ∂volume =
      (meanRelativeDensitySq Ω π g * π x - 2 * (g x * π x)) + (g x) ^ 2 * π x := by
  set c := meanRelativeDensitySq Ω π g
  have heq : (fun y ↦ (g y - g x) ^ 2 * π x * π y) =
      fun y ↦ (π x * ((g y) ^ 2 * π y) - (2 * (g x * π x)) * (g y * π y)) +
        ((g x) ^ 2 * π x) * π y := by
    ext y; ring
  have hint_y : IntegrableOn (fun y ↦ π x * ((g y) ^ 2 * π y) -
      (2 * (g x * π x)) * (g y * π y)) Ω volume :=
    (hg2_int.const_mul (π x)).sub (hg1_int.const_mul (2 * (g x * π x)))
  rw [heq, integral_add hint_y (hπ_int.const_mul ((g x) ^ 2 * π x)),
    integral_sub (hg2_int.const_mul (π x)) (hg1_int.const_mul (2 * (g x * π x))),
    integral_const_mul, integral_const_mul, integral_const_mul, ← meanRelativeDensitySq_def,
    hg1_mass, hπ_mass]
  change (π x * c - 2 * (g x * π x) * 1) + (g x) ^ 2 * π x * 1 =
    (c * π x - 2 * (g x * π x)) + (g x) ^ 2 * π x
  ring

/-- Double-integral variance identity for the relative density $g$:
$\int_\Omega \int_\Omega (g(y) - g(x))^2 \pi(x) \pi(y)\,dy\,dx = 2 D_t$. -/
theorem double_integral_sq_sub_eq_two_mul_chiSqDivergence {Ω : Set (Euc d)} {π ρ g : Euc d → ℝ}
    (hΩ : MeasurableSet Ω) (hπ_ne : ∀ x ∈ Ω, π x ≠ 0)
    (hρ_eq : ∀ x ∈ Ω, ρ x = g x * π x) (hπ_int : IntegrableOn π Ω volume)
    (hg1_int : IntegrableOn (fun x ↦ g x * π x) Ω volume)
    (hg2_int : IntegrableOn (fun x ↦ (g x) ^ 2 * π x) Ω volume)
    (hπ_mass : ∫ x in Ω, π x ∂volume = 1) (hg1_mass : ∫ x in Ω, g x * π x ∂volume = 1) :
    ∫ x in Ω, ∫ y in Ω, (g y - g x) ^ 2 * π x * π y ∂volume ∂volume =
      2 * chiSqDivergence Ω π ρ := by
  set c := meanRelativeDensitySq Ω π g
  simp_rw [setIntegral_sq_sub_mul_pi_eq hπ_int hg1_int hg2_int hπ_mass hg1_mass]
  have hint_x : IntegrableOn (fun x ↦ c * π x - 2 * (g x * π x)) Ω volume :=
    (hπ_int.const_mul c).sub (hg1_int.const_mul 2)
  rw [integral_add hint_x hg2_int, integral_sub (hπ_int.const_mul c) (hg1_int.const_mul 2),
    integral_const_mul, integral_const_mul, hπ_mass, hg1_mass, ← meanRelativeDensitySq_def,
    chiSqDivergence_of_eq_mul_pi hΩ hπ_ne hρ_eq]
  change (c * 1 - 2 * 1) + c = 2 * (c - 1); ring

/-- Third dissipation term bound in terms of $\chi^2$-divergence $D_t$:
$2\tau_2 \int_\Omega \int_\Omega \min(\hat{g}(x), \hat{g}(y))(g(y) - g(x)) g(x)\pi(x)\pi(y)
\le -2\tau_2 \widehat{G}_t D_t$. -/
theorem mh_dissipation_le_neg_two_mul_chiSqDivergence {Ω : Set (Euc d)} {π ρ g gHat : Euc d → ℝ}
    {τ₂ G_hat : ℝ} (hΩ : MeasurableSet Ω) (hτ₂ : 0 ≤ τ₂) (hπ_pos : ∀ x ∈ Ω, 0 < π x)
    (hρ_eq : ∀ x ∈ Ω, ρ x = g x * π x) (hgHat_ge : ∀ x ∈ Ω, G_hat ≤ gHat x)
    (hπ_int : IntegrableOn π Ω volume)
    (hg1_int : IntegrableOn (fun x ↦ g x * π x) Ω volume)
    (hg2_int : IntegrableOn (fun x ↦ (g x) ^ 2 * π x) Ω volume)
    (hπ_mass : ∫ x in Ω, π x ∂volume = 1) (hg1_mass : ∫ x in Ω, g x * π x ∂volume = 1)
    (hF : Integrable (uncurry fun x y ↦
      min (gHat x) (gHat y) * (g y - g x) * g x * π x * π y)
      ((volume.restrict Ω).prod (volume.restrict Ω))) :
    2 * τ₂ * ∫ x in Ω, ∫ y in Ω,
        min (gHat x) (gHat y) * (g y - g x) * g x * π x * π y ∂volume ∂volume ≤
      -2 * τ₂ * G_hat * chiSqDivergence Ω π ρ := by
  have hsym := mh_double_integral_symmetrization hF
  have hvar := double_integral_sq_sub_eq_two_mul_chiSqDivergence hΩ
    (fun x hx ↦ (hπ_pos x hx).ne') hρ_eq hπ_int hg1_int hg2_int hπ_mass hg1_mass
  set μ := volume.restrict Ω
  set K : Euc d → Euc d → ℝ := fun x y ↦ min (gHat x) (gHat y) * (g y - g x) ^ 2 * π x * π y
  have hK_prod : Integrable (uncurry K) (μ.prod μ) := by
    have heq : uncurry K = fun p : Euc d × Euc d ↦
        -((min (gHat p.1) (gHat p.2) * (g p.2 - g p.1) * g p.1 * π p.1 * π p.2) +
          (min (gHat p.2) (gHat p.1) * (g p.1 - g p.2) * g p.2 * π p.2 * π p.1)) := by
      ext ⟨x, y⟩; dsimp only [uncurry, K]; rw [min_comm (gHat y) (gHat x)]; ring
    rw [heq]; exact (hF.add hF.swap).neg
  have hS_inner_int : ∀ x : Euc d, Integrable (fun y ↦ (g y - g x) ^ 2 * π x * π y) μ :=
    fun x ↦ by
      have heq : (fun y ↦ (g y - g x) ^ 2 * π x * π y) =
          fun y ↦ (π x * ((g y) ^ 2 * π y) - (2 * (g x * π x)) * (g y * π y)) +
            ((g x) ^ 2 * π x) * π y := by
        ext y; ring
      rw [heq]
      exact ((hg2_int.const_mul (π x)).sub (hg1_int.const_mul (2 * (g x * π x)))).add
        (hπ_int.const_mul ((g x) ^ 2 * π x))
  have hS_outer_int : Integrable (fun x ↦ ∫ y, (g y - g x) ^ 2 * π x * π y ∂μ) μ := by
    dsimp only [μ]
    simp_rw [setIntegral_sq_sub_mul_pi_eq hπ_int hg1_int hg2_int hπ_mass hg1_mass]
    exact ((hπ_int.const_mul _).sub (hg1_int.const_mul 2)).add hg2_int
  have hmono : G_hat * ∫ x, ∫ y, (g y - g x) ^ 2 * π x * π y ∂μ ∂μ ≤
      ∫ x, ∫ y, K x y ∂μ ∂μ := by
    rw [← integral_const_mul]
    refine integral_mono_ae (hS_outer_int.const_mul G_hat) hK_prod.integral_prod_left ?_
    filter_upwards [ae_restrict_mem hΩ, hK_prod.prod_right_ae] with x hx hKx
    rw [← integral_const_mul]
    refine integral_mono_ae ((hS_inner_int x).const_mul G_hat) hKx ?_
    filter_upwards [ae_restrict_mem hΩ] with y hy
    dsimp only [K]
    have hmin : G_hat ≤ min (gHat x) (gHat y) := le_min (hgHat_ge x hx) (hgHat_ge y hy)
    have hpos : 0 ≤ (g y - g x) ^ 2 * π x * π y :=
      mul_nonneg (mul_nonneg (sq_nonneg _) (hπ_pos x hx).le) (hπ_pos y hy).le
    calc G_hat * ((g y - g x) ^ 2 * π x * π y)
        ≤ min (gHat x) (gHat y) * ((g y - g x) ^ 2 * π x * π y) :=
            mul_le_mul_of_nonneg_right hmin hpos
      _ = min (gHat x) (gHat y) * (g y - g x) ^ 2 * π x * π y := by ring
  have hrew : 2 * τ₂ * ∫ x, ∫ y, min (gHat x) (gHat y) * (g y - g x) * g x * π x * π y ∂μ ∂μ =
      -τ₂ * ∫ x, ∫ y, K x y ∂μ ∂μ := by
    calc 2 * τ₂ * ∫ x, ∫ y, min (gHat x) (gHat y) * (g y - g x) * g x * π x * π y ∂μ ∂μ
        = τ₂ * (2 * ∫ x, ∫ y, min (gHat x) (gHat y) * (g y - g x) * g x * π x * π y ∂μ ∂μ) := by
            ring
      _ = τ₂ * (-∫ x, ∫ y, K x y ∂μ ∂μ) := by rw [hsym]
      _ = -τ₂ * ∫ x, ∫ y, K x y ∂μ ∂μ := by ring
  rw [hrew]
  have hvar2 : -2 * τ₂ * G_hat * chiSqDivergence Ω π ρ =
      -τ₂ * (G_hat * ∫ x, ∫ y, (g y - g x) ^ 2 * π x * π y ∂μ ∂μ) := by
    rw [hvar]; ring
  rw [hvar2]; nlinarith

/-- Metropolis–Hastings dissipation bound for the exploration-adjusted $\chi^2$-divergence
(Eq. (16)). -/
theorem mh_dissipation_le {Ω Ω_t : Set (Euc d)} {π ρ g gHat : Euc d → ℝ} {τ₂ G_hat : ℝ}
    (hΩ : MeasurableSet Ω) (hτ₂ : 0 ≤ τ₂) (hG_hat_nonneg : 0 ≤ G_hat)
    (hπ_pos : ∀ x ∈ Ω, 0 < π x) (hρ_eq : ∀ x ∈ Ω, ρ x = g x * π x)
    (hgHat_ge : ∀ x ∈ Ω, G_hat ≤ gHat x) (hπ_int : IntegrableOn π Ω volume)
    (hg1_int : IntegrableOn (fun x ↦ g x * π x) Ω volume)
    (hg2_int : IntegrableOn (fun x ↦ (g x) ^ 2 * π x) Ω volume)
    (hπ_mass : ∫ x in Ω, π x ∂volume = 1) (hg1_mass : ∫ x in Ω, g x * π x ∂volume = 1)
    (hF : Integrable (uncurry fun x y ↦
      min (gHat x) (gHat y) * (g y - g x) * g x * π x * π y)
      ((volume.restrict Ω).prod (volume.restrict Ω)))
    (hZ_pos : 0 < explorationRate Ω_t π) (hZ_le_one : explorationRate Ω_t π ≤ 1) :
    2 * τ₂ * ∫ x in Ω, ∫ y in Ω,
        min (gHat x) (gHat y) * (g y - g x) * g x * π x * π y ∂volume ∂volume ≤
      -2 * τ₂ * G_hat * (chiSqDivergence Ω π ρ + 1 - 1 / explorationRate Ω_t π) := by
  have h1 := mh_dissipation_le_neg_two_mul_chiSqDivergence hΩ hτ₂ hπ_pos hρ_eq hgHat_ge hπ_int
    hg1_int hg2_int hπ_mass hg1_mass hF
  have hZ_inv : 1 ≤ 1 / explorationRate Ω_t π := (le_div_iff₀ hZ_pos).mpr (by linarith)
  have hD_le : chiSqDivergence Ω π ρ + 1 - 1 / explorationRate Ω_t π ≤ chiSqDivergence Ω π ρ := by
    linarith
  have hcoeff_nonneg : 0 ≤ 2 * τ₂ * G_hat := by positivity
  nlinarith

end MHDissipation

/-! ### 3. Minimum-Ratio PDE Lower Bound, Envelope Derivative, and Grönwall Bounds -/

section MinRatioBounds

/-- Spatial-minimizer lower bound for the relative-density PDE right-hand side (Eq. (17)):
$\tau_2 \widehat{G}_t (1 - G_t) \le \mathrm{bdecRelativeRHS}\ V\ \pi\ \Omega\ \tau_1\ \tau_2\ g\
\hat{g}\ x_t$. -/
theorem bdecRelativeRHS_at_minimizer_ge {V π g gHat : Euc d → ℝ} {Ω : Set (Euc d)}
    {τ₁ τ₂ G_t G_hat : ℝ} {x_t : Euc d} (hΩ : MeasurableSet Ω) (hτ₁ : 0 ≤ τ₁) (hτ₂ : 0 ≤ τ₂)
    (hG_nonneg : 0 ≤ G_t) (hG_le_mean : G_t ≤ meanRelativeDensitySq Ω π g) (hg_min : g x_t = G_t)
    (hg_ge : ∀ y ∈ Ω, G_t ≤ g y) (hgHat_xt : G_hat ≤ gHat x_t) (hgHat_ge : ∀ y ∈ Ω, G_hat ≤ gHat y)
    (hgrad : eucGrad g x_t = 0) (hlap : 0 ≤ eucLaplacian g x_t) (hπ_nonneg : ∀ y ∈ Ω, 0 ≤ π y)
    (hπ_int : IntegrableOn π Ω volume) (hg1_int : IntegrableOn (fun y ↦ g y * π y) Ω volume)
    (hmh_int : IntegrableOn (fun y ↦ min (gHat x_t) (gHat y) * (g y - g x_t) * π y) Ω volume)
    (hπ_mass : ∫ y in Ω, π y ∂volume = 1) (hg1_mass : ∫ y in Ω, g y * π y ∂volume = 1) :
    τ₂ * G_hat * (1 - G_t) ≤ bdecRelativeRHS V π Ω τ₁ τ₂ g gHat x_t := by
  rw [bdecRelativeRHS_apply, hgrad, inner_zero_right, neg_zero, zero_add, hg_min]
  rw [hg_min] at hmh_int
  have hbd_nonpos : τ₁ * (G_t - meanRelativeDensitySq Ω π g) * G_t ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hτ₁ (sub_nonpos.mpr hG_le_mean))
      hG_nonneg
  have hlow_int : IntegrableOn (fun y ↦ G_hat * (g y * π y - G_t * π y)) Ω volume :=
    (hg1_int.sub (hπ_int.const_mul G_t)).const_mul G_hat
  have hlow_val : ∫ y in Ω, G_hat * (g y * π y - G_t * π y) ∂volume = G_hat * (1 - G_t) := by
    rw [integral_const_mul, integral_sub hg1_int (hπ_int.const_mul G_t), integral_const_mul,
      hg1_mass, hπ_mass, mul_one]
  have hmh_ge : G_hat * (1 - G_t) ≤
      ∫ y in Ω, min (gHat x_t) (gHat y) * (g y - G_t) * π y ∂volume := by
    rw [← hlow_val]
    refine setIntegral_mono_on hlow_int hmh_int hΩ fun y hy ↦ ?_
    have hmin : G_hat ≤ min (gHat x_t) (gHat y) := le_min hgHat_xt (hgHat_ge y hy)
    have hdiff : 0 ≤ (g y - G_t) * π y := mul_nonneg (sub_nonneg.mpr (hg_ge y hy)) (hπ_nonneg y hy)
    calc G_hat * (g y * π y - G_t * π y)
        = G_hat * ((g y - G_t) * π y) := by ring
      _ ≤ min (gHat x_t) (gHat y) * ((g y - G_t) * π y) := mul_le_mul_of_nonneg_right hmin hdiff
      _ = min (gHat x_t) (gHat y) * (g y - G_t) * π y := by ring
  have hτ₂_mh : τ₂ * G_hat * (1 - G_t) ≤
      τ₂ * ∫ y in Ω, min (gHat x_t) (gHat y) * (g y - G_t) * π y ∂volume := by
    calc τ₂ * G_hat * (1 - G_t) = τ₂ * (G_hat * (1 - G_t)) := by ring
      _ ≤ τ₂ * ∫ y in Ω, min (gHat x_t) (gHat y) * (g y - G_t) * π y ∂volume :=
          mul_le_mul_of_nonneg_left hmh_ge hτ₂
  linarith

/-- Spatial-minimizer lower bound when $\tau_2 = 0$, requiring no global lower bound on
$\Omega \setminus \Omega_t$:
$0 \le \mathrm{bdecRelativeRHS}\ V\ \pi\ \Omega\ \tau_1\ 0\ g\ \hat{g}\ x_t$. -/
theorem bdecRelativeRHS_at_minimizer_ge_of_tau2_eq_zero {V π g gHat : Euc d → ℝ} {Ω : Set (Euc d)}
    {τ₁ τ₂ G_t : ℝ} {x_t : Euc d} (hτ₁ : 0 ≤ τ₁) (hτ₂ : τ₂ = 0) (hG_nonneg : 0 ≤ G_t)
    (hG_le_mean : G_t ≤ meanRelativeDensitySq Ω π g) (hg_min : g x_t = G_t)
    (hgrad : eucGrad g x_t = 0) (hlap : 0 ≤ eucLaplacian g x_t) :
    0 ≤ bdecRelativeRHS V π Ω τ₁ τ₂ g gHat x_t := by
  rw [bdecRelativeRHS_apply, hgrad, inner_zero_right, neg_zero, zero_add, hg_min, hτ₂, zero_mul,
    add_zero]
  have hbd_nonpos : τ₁ * (G_t - meanRelativeDensitySq Ω π g) * G_t ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hτ₁ (sub_nonpos.mpr hG_le_mean))
      hG_nonneg
  linarith

/-- Logistic spatial-minimizer lower bound for the relative-density PDE right-hand side:
$\tau_1 (1 - G_t) G_t + \tau_2 \widehat{G}_t (1 - G_t) \le
\mathrm{bdecRelativeRHS}\ V\ \pi\ \Omega\ \tau_1\ \tau_2\ g\ \hat{g}\ x_t$. -/
theorem bdecRelativeRHS_at_minimizer_ge_logistic {V π g gHat : Euc d → ℝ} {Ω : Set (Euc d)}
    {τ₁ τ₂ G_t G_hat : ℝ} {x_t : Euc d} (hΩ : MeasurableSet Ω) (hτ₁ : 0 ≤ τ₁) (hτ₂ : 0 ≤ τ₂)
    (hG_nonneg : 0 ≤ G_t) (hmean : 1 ≤ meanRelativeDensitySq Ω π g) (hg_min : g x_t = G_t)
    (hg_ge : ∀ y ∈ Ω, G_t ≤ g y) (hgHat_xt : G_hat ≤ gHat x_t) (hgHat_ge : ∀ y ∈ Ω, G_hat ≤ gHat y)
    (hgrad : eucGrad g x_t = 0) (hlap : 0 ≤ eucLaplacian g x_t) (hπ_nonneg : ∀ y ∈ Ω, 0 ≤ π y)
    (hπ_int : IntegrableOn π Ω volume) (hg1_int : IntegrableOn (fun y ↦ g y * π y) Ω volume)
    (hmh_int : IntegrableOn (fun y ↦ min (gHat x_t) (gHat y) * (g y - g x_t) * π y) Ω volume)
    (hπ_mass : ∫ y in Ω, π y ∂volume = 1) (hg1_mass : ∫ y in Ω, g y * π y ∂volume = 1) :
    τ₁ * (1 - G_t) * G_t + τ₂ * G_hat * (1 - G_t) ≤ bdecRelativeRHS V π Ω τ₁ τ₂ g gHat x_t := by
  rw [bdecRelativeRHS_apply, hgrad, inner_zero_right, neg_zero, zero_add, hg_min]
  rw [hg_min] at hmh_int
  have hbd_le : τ₁ * (1 - G_t) * G_t ≤ -(τ₁ * (G_t - meanRelativeDensitySq Ω π g) * G_t) := by
    have hdiff : 1 - G_t ≤ meanRelativeDensitySq Ω π g - G_t := sub_le_sub_right hmean G_t
    have hmul : τ₁ * (1 - G_t) * G_t ≤ τ₁ * (meanRelativeDensitySq Ω π g - G_t) * G_t :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdiff hτ₁) hG_nonneg
    linarith
  have hlow_int : IntegrableOn (fun y ↦ G_hat * (g y * π y - G_t * π y)) Ω volume :=
    (hg1_int.sub (hπ_int.const_mul G_t)).const_mul G_hat
  have hlow_val : ∫ y in Ω, G_hat * (g y * π y - G_t * π y) ∂volume = G_hat * (1 - G_t) := by
    rw [integral_const_mul, integral_sub hg1_int (hπ_int.const_mul G_t), integral_const_mul,
      hg1_mass, hπ_mass, mul_one]
  have hmh_ge : G_hat * (1 - G_t) ≤
      ∫ y in Ω, min (gHat x_t) (gHat y) * (g y - G_t) * π y ∂volume := by
    rw [← hlow_val]
    refine setIntegral_mono_on hlow_int hmh_int hΩ fun y hy ↦ ?_
    have hmin : G_hat ≤ min (gHat x_t) (gHat y) := le_min hgHat_xt (hgHat_ge y hy)
    have hdiff : 0 ≤ (g y - G_t) * π y := mul_nonneg (sub_nonneg.mpr (hg_ge y hy)) (hπ_nonneg y hy)
    calc G_hat * (g y * π y - G_t * π y)
        = G_hat * ((g y - G_t) * π y) := by ring
      _ ≤ min (gHat x_t) (gHat y) * ((g y - G_t) * π y) := mul_le_mul_of_nonneg_right hmin hdiff
      _ = min (gHat x_t) (gHat y) * (g y - G_t) * π y := by ring
  have hτ₂_mh : τ₂ * G_hat * (1 - G_t) ≤
      τ₂ * ∫ y in Ω, min (gHat x_t) (gHat y) * (g y - G_t) * π y ∂volume := by
    calc τ₂ * G_hat * (1 - G_t) = τ₂ * (G_hat * (1 - G_t)) := by ring
      _ ≤ τ₂ * ∫ y in Ω, min (gHat x_t) (gHat y) * (g y - G_t) * π y ∂volume :=
          mul_le_mul_of_nonneg_left hmh_ge hτ₂
  linarith

/-- Logistic spatial-minimizer lower bound when $\tau_2 = 0$, requiring no global lower bound on
$\Omega \setminus \Omega_t$:
$\tau_1 (1 - G_t) G_t \le \mathrm{bdecRelativeRHS}\ V\ \pi\ \Omega\ \tau_1\ 0\ g\ \hat{g}\ x_t$. -/
theorem bdecRelativeRHS_at_minimizer_ge_of_tau2_eq_zero_logistic {V π g gHat : Euc d → ℝ}
    {Ω : Set (Euc d)} {τ₁ τ₂ G_t : ℝ} {x_t : Euc d} (hτ₁ : 0 ≤ τ₁) (hτ₂ : τ₂ = 0)
    (hG_nonneg : 0 ≤ G_t) (hmean : 1 ≤ meanRelativeDensitySq Ω π g) (hg_min : g x_t = G_t)
    (hgrad : eucGrad g x_t = 0) (hlap : 0 ≤ eucLaplacian g x_t) :
    τ₁ * (1 - G_t) * G_t ≤ bdecRelativeRHS V π Ω τ₁ τ₂ g gHat x_t := by
  rw [bdecRelativeRHS_apply, hgrad, inner_zero_right, neg_zero, zero_add, hg_min, hτ₂, zero_mul,
    add_zero]
  have hdiff : 1 - G_t ≤ meanRelativeDensitySq Ω π g - G_t := sub_le_sub_right hmean G_t
  have hbd_le : τ₁ * (1 - G_t) * G_t ≤ -(τ₁ * (G_t - meanRelativeDensitySq Ω π g) * G_t) := by
    have hmul : τ₁ * (1 - G_t) * G_t ≤ τ₁ * (meanRelativeDensitySq Ω π g - G_t) * G_t :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdiff hτ₁) hG_nonneg
    linarith
  linarith

/-- Danskin touching-function derivative lemma: if $f_1(t) = f_2(t)$ and $f_1 \le f_2$ on a
neighborhood of $t$, and both $f_1$ and $f_2$ are differentiable at $t$, then their derivatives at
$t$ coincide. -/
theorem hasDerivAt_eq_of_eq_of_le_nhds {f₁ f₂ : ℝ → ℝ} {t d₁ d₂ : ℝ} (heq : f₁ t = f₂ t)
    (hle : ∀ᶠ s in 𝓝 t, f₁ s ≤ f₂ s) (hf₁ : HasDerivAt f₁ d₁ t) (hf₂ : HasDerivAt f₂ d₂ t) :
    d₁ = d₂ := by
  have hmin : IsLocalMin (fun s ↦ f₂ s - f₁ s) t := by
    refine hle.mono fun s hs ↦ ?_
    change f₂ t - f₁ t ≤ f₂ s - f₁ s
    rw [heq, sub_self, sub_nonneg]; exact hs
  have h0 : deriv (fun s ↦ f₂ s - f₁ s) t = 0 := hmin.deriv_eq_zero
  have hsub : HasDerivAt (fun s ↦ f₂ s - f₁ s) (d₂ - d₁) t := hf₂.sub hf₁
  rw [hsub.deriv] at h0
  linarith

/-- At an interior minimum $x \in U$ of a differentiable function $g$ on an open set $U$, the
Euclidean Riesz gradient vanishes: $\nabla g(x) = 0$. -/
theorem eucGrad_eq_zero_of_isMinOn_isOpen {U : Set (Euc d)} {g : Euc d → ℝ} {x : Euc d}
    (hU : IsOpen U) (hx : x ∈ U) (hg : DifferentiableAt ℝ g x) (hmin : ∀ y ∈ U, g x ≤ g y) :
    eucGrad g x = 0 := by
  have hloc : IsLocalMin g x := Eventually.mono (hU.mem_nhds hx) hmin
  have hf : fderiv ℝ g x = 0 := hloc.hasFDerivAt_eq_zero hg.hasFDerivAt
  apply ext_inner_right ℝ; intro v
  rw [inner_eucGrad, hf]; simp

/-- At an interior minimum $x \in U$ of a $C^2$ function $g$ on an open set $U$, the Euclidean
Laplacian is nonnegative: $0 \le \Delta g(x)$ (via `TauCeti.laplacian_nonneg_of_isLocalMin`). -/
theorem eucLaplacian_nonneg_of_isMinOn_isOpen {U : Set (Euc d)} {g : Euc d → ℝ} {x : Euc d}
    (hU : IsOpen U) (hx : x ∈ U) (hg : ContDiffAt ℝ 2 g x) (hmin : ∀ y ∈ U, g x ≤ g y) :
    0 ≤ eucLaplacian g x := by
  have hloc : IsLocalMin g x := Eventually.mono (hU.mem_nhds hx) hmin
  have hfdiff : DifferentiableAt ℝ (fderiv ℝ g) x :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  rw [eucLaplacian_eq_laplacian_of_differentiableAt_fderiv hfdiff]
  exact TauCeti.laplacian_nonneg_of_isLocalMin hg hloc

/-- Variable-rate Grönwall lower bound for the minimum density ratio $G_t$ (Eq. (18)):
$G_t \ge 1 - (1 - G_{t_0}) \exp(-\Phi(t))$. -/
theorem min_ratio_lower_bound_of_hasDerivAt_ge {G Φ r : ℝ → ℝ} {t₀ t : ℝ} (ht : t₀ ≤ t)
    (hG_cont : ContinuousOn G (Icc t₀ t)) (hΦ_cont : ContinuousOn Φ (Icc t₀ t))
    (hΦ_t₀ : Φ t₀ = 0) (hG_diff : ∀ s ∈ Ioo t₀ t, DifferentiableAt ℝ G s)
    (hΦ_deriv : ∀ s ∈ Ioo t₀ t, HasDerivAt Φ (r s) s)
    (hG_deriv : ∀ s ∈ Ioo t₀ t, r s * (1 - G s) ≤ deriv G s) :
    1 - (1 - G t₀) * Real.exp (-Φ t) ≤ G t := by
  let f : ℝ → ℝ := fun s ↦ (1 - G s) * Real.exp (Φ s)
  have hf_cont : ContinuousOn f (Icc t₀ t) :=
    (continuousOn_const.sub hG_cont).mul (Real.continuous_exp.comp_continuousOn hΦ_cont)
  have hf_hasDeriv : ∀ s ∈ Ioo t₀ t,
      HasDerivAt f ((-deriv G s + (1 - G s) * r s) * Real.exp (Φ s)) s := fun s hs ↦ by
    have hd1 : HasDerivAt (fun u ↦ 1 - G u) (-deriv G s) s := by
      have hsub := (hasDerivAt_const s (1 : ℝ)).sub (hG_diff s hs).hasDerivAt
      rw [zero_sub] at hsub; exact hsub
    have hmul := hd1.mul (hΦ_deriv s hs).exp; convert hmul using 1; ring
  have hf_anti : AntitoneOn f (Icc t₀ t) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc t₀ t) hf_cont (fun s hs ↦ ?_) (fun s hs ↦ ?_)
    · rw [interior_Icc] at hs
      exact (hf_hasDeriv s hs).differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at hs
      rw [(hf_hasDeriv s hs).deriv]
      have h1 : -deriv G s + (1 - G s) * r s ≤ 0 := by linarith [hG_deriv s hs]
      exact mul_nonpos_of_nonpos_of_nonneg h1 (Real.exp_nonneg _)
  have hle : f t ≤ f t₀ := hf_anti ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  dsimp only [f] at hle
  rw [hΦ_t₀, Real.exp_zero, mul_one] at hle
  have hmul := mul_le_mul_of_nonneg_right hle (Real.exp_nonneg (-Φ t))
  rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at hmul; linarith

/-- Constant-rate exponential lower bound for the minimum density ratio $G_t$ (Eq. (19)):
$G_t \ge 1 - (1 - G_{t_0}) e^{-\tau_2 c (t - t_0)}$. -/
theorem min_ratio_lower_bound_of_deriv_ge {G : ℝ → ℝ} {τ₂ c t₀ t : ℝ} (ht : t₀ ≤ t)
    (hG_cont : ContinuousOn G (Icc t₀ t)) (hG_diff : ∀ s ∈ Ioo t₀ t, DifferentiableAt ℝ G s)
    (hG_deriv : ∀ s ∈ Ioo t₀ t, τ₂ * c * (1 - G s) ≤ deriv G s) :
    1 - (1 - G t₀) * Real.exp (-τ₂ * c * (t - t₀)) ≤ G t := by
  have hΦ_cont : ContinuousOn (fun s ↦ τ₂ * c * (s - t₀)) (Icc t₀ t) :=
    continuousOn_const.mul (continuousOn_id.sub continuousOn_const)
  have hΦ_deriv : ∀ s ∈ Ioo t₀ t, HasDerivAt (fun s ↦ τ₂ * c * (s - t₀)) (τ₂ * c) s :=
    fun s _ ↦ by simpa using ((hasDerivAt_id s).sub_const t₀).const_mul (τ₂ * c)
  have h := min_ratio_lower_bound_of_hasDerivAt_ge (Φ := fun s ↦ τ₂ * c * (s - t₀))
    (r := fun _ ↦ τ₂ * c) ht hG_cont hΦ_cont (by ring) hG_diff hΦ_deriv hG_deriv
  rwa [show -(τ₂ * c * (t - t₀)) = -τ₂ * c * (t - t₀) by ring] at h

private lemma min_ratio_logistic_lower_bound_of_pos {G : ℝ → ℝ} {t₁ s M : ℝ} (hs : t₁ ≤ s)
    (hG₁ : Real.exp (-M) ≤ G t₁) (hG_pos : ∀ u ∈ Icc t₁ s, 0 < G u)
    (hG_cont : ContinuousOn G (Icc t₁ s)) (hG_diff : ∀ u ∈ Ioo t₁ s, DifferentiableAt ℝ G u)
    (hG_deriv : ∀ u ∈ Ioo t₁ s, G u * (1 - G u) ≤ deriv G u) :
    1 / (Real.exp (-(s - t₁)) * (Real.exp M - 1) + 1) ≤ G s := by
  rcases hs.eq_or_lt with rfl | _
  · rw [sub_self, neg_zero, Real.exp_zero, one_mul, sub_add_cancel, one_div, ← Real.exp_neg]
    exact hG₁
  let f : ℝ → ℝ := fun u ↦ ((G u)⁻¹ - 1) * Real.exp u
  have hf_cont : ContinuousOn f (Icc t₁ s) :=
    ((hG_cont.inv₀ fun u hu ↦ (hG_pos u hu).ne').sub continuousOn_const).mul
      Real.continuous_exp.continuousOn
  have hf_hasDeriv : ∀ u ∈ Ioo t₁ s,
      HasDerivAt f (-(deriv G u - G u * (1 - G u)) / G u ^ 2 * Real.exp u) u := fun u hu ↦ by
    have hGu_ne : G u ≠ 0 := (hG_pos u (Ioo_subset_Icc_self hu)).ne'
    have hd_inv : HasDerivAt (fun x ↦ (G x)⁻¹ - 1) (-deriv G u / G u ^ 2) u :=
      ((hG_diff u hu).hasDerivAt.inv hGu_ne).sub_const 1
    have hmul := hd_inv.mul (Real.hasDerivAt_exp u)
    convert hmul using 1
    field_simp [hGu_ne]
    ring
  have hf_anti : AntitoneOn f (Icc t₁ s) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc t₁ s) hf_cont (fun u hu ↦ ?_) (fun u hu ↦ ?_)
    · rw [interior_Icc] at hu
      exact (hf_hasDeriv u hu).differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at hu
      rw [(hf_hasDeriv u hu).deriv]
      have h1 : 0 ≤ deriv G u - G u * (1 - G u) := sub_nonneg.mpr (hG_deriv u hu)
      exact mul_nonpos_of_nonpos_of_nonneg
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr h1) (sq_nonneg _)) (Real.exp_nonneg _)
  have hle : f s ≤ f t₁ := hf_anti ⟨le_rfl, hs⟩ ⟨hs, le_rfl⟩ hs
  have hmul : f s * Real.exp (-s) ≤ f t₁ * Real.exp (-s) :=
    mul_le_mul_of_nonneg_right hle (Real.exp_nonneg _)
  have hleft : f s * Real.exp (-s) = (G s)⁻¹ - 1 := by
    dsimp only [f]
    rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  have hright : f t₁ * Real.exp (-s) = ((G t₁)⁻¹ - 1) * Real.exp (-(s - t₁)) := by
    dsimp only [f]
    rw [mul_assoc, ← Real.exp_add, show t₁ + -s = -(s - t₁) by ring]
  rw [hleft, hright] at hmul
  have hinv_t₁ : (G t₁)⁻¹ - 1 ≤ Real.exp M - 1 := by
    have hinv : (G t₁)⁻¹ ≤ (Real.exp (-M))⁻¹ := inv_anti₀ (Real.exp_pos (-M)) hG₁
    rw [Real.exp_neg, inv_inv] at hinv
    linarith
  have hstep : (G s)⁻¹ - 1 ≤ Real.exp (-(s - t₁)) * (Real.exp M - 1) := by
    have hmul' := mul_le_mul_of_nonneg_right hinv_t₁ (Real.exp_nonneg (-(s - t₁)))
    linarith
  have hinv_s : (G s)⁻¹ ≤ Real.exp (-(s - t₁)) * (Real.exp M - 1) + 1 := by linarith
  have hGs_pos : 0 < G s := hG_pos s ⟨hs, le_rfl⟩
  have hGs_inv_pos : 0 < (G s)⁻¹ := inv_pos.mpr hGs_pos
  have hres := inv_anti₀ hGs_inv_pos hinv_s
  rwa [inv_inv, ← one_div] at hres

/-- Logistic ODE comparison lower bound for the minimum density ratio $G_t$:
if $G(t_1) \ge e^{-M}$, $G \ge 0$ on $[t_1, t]$, and $G'(s) \ge G(s)(1 - G(s))$ on $(t_1, t)$,
then $G(t) \ge \frac{1}{e^{-(t - t_1)} (e^M - 1) + 1}$. -/
theorem min_ratio_logistic_lower_bound_of_deriv_ge {G : ℝ → ℝ} {t₁ t M : ℝ} (ht : t₁ ≤ t)
    (hM : 0 ≤ M) (hG₁ : Real.exp (-M) ≤ G t₁) (hG_nonneg : ∀ s ∈ Icc t₁ t, 0 ≤ G s)
    (hG_cont : ContinuousOn G (Icc t₁ t)) (hG_diff : ∀ s ∈ Ioo t₁ t, DifferentiableAt ℝ G s)
    (hG_deriv : ∀ s ∈ Ioo t₁ t, G s * (1 - G s) ≤ deriv G s) :
    1 / (Real.exp (-(t - t₁)) * (Real.exp M - 1) + 1) ≤ G t := by
  have hG_pos : ∀ s ∈ Icc t₁ t, 0 < G s := by
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨s_bad, hs_bad_mem, hs_bad_le⟩
    let Z : Set ℝ := Icc t₁ t ∩ G ⁻¹' {0}
    have hs_bad_eq : G s_bad = 0 := le_antisymm hs_bad_le (hG_nonneg s_bad hs_bad_mem)
    have hZ_ne : Z.Nonempty := ⟨s_bad, hs_bad_mem, hs_bad_eq⟩
    have hZ_bdd : BddBelow Z := ⟨t₁, fun _ hu ↦ hu.1.1⟩
    have hZ_closed : IsClosed Z :=
      hG_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
    let s₀ : ℝ := sInf Z
    have hs₀_mem : s₀ ∈ Z := hZ_closed.csInf_mem hZ_ne hZ_bdd
    have hs₀_Icc : s₀ ∈ Icc t₁ t := hs₀_mem.1
    have hs₀_eq : G s₀ = 0 := hs₀_mem.2
    have ht₁_lt_s₀ : t₁ < s₀ := by
      refine lt_of_le_of_ne hs₀_Icc.1 fun heq ↦ ?_
      have hpos : 0 < G t₁ := lt_of_lt_of_le (Real.exp_pos (-M)) hG₁
      rw [heq, hs₀_eq] at hpos
      exact lt_irrefl 0 hpos
    have hlower : ∀ s ∈ Ioo t₁ s₀, Real.exp (-M) ≤ G s := by
      intro s hs
      have hs_Icc : Icc t₁ s ⊆ Icc t₁ t := Icc_subset_Icc_right (hs.2.le.trans hs₀_Icc.2)
      have hs_Ioo : Ioo t₁ s ⊆ Ioo t₁ t := Ioo_subset_Ioo_right (hs.2.le.trans hs₀_Icc.2)
      have hpos_s : ∀ u ∈ Icc t₁ s, 0 < G u := by
        intro u hu
        have hu_Icc : u ∈ Icc t₁ t := hs_Icc hu
        have hu_lt : u < s₀ := lt_of_le_of_lt hu.2 hs.2
        have hu_notZ : u ∉ Z := notMem_of_lt_csInf hu_lt hZ_bdd
        have hu_ne : G u ≠ 0 := fun h0 ↦ hu_notZ ⟨hu_Icc, h0⟩
        exact lt_of_le_of_ne (hG_nonneg u hu_Icc) hu_ne.symm
      have hbound := min_ratio_logistic_lower_bound_of_pos hs.1.le hG₁ hpos_s
        (hG_cont.mono hs_Icc) (fun u hu ↦ hG_diff u (hs_Ioo hu))
        (fun u hu ↦ hG_deriv u (hs_Ioo hu))
      have hexp_le : Real.exp (-(s - t₁)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sub_nonneg.mpr hs.1.le))
      have hM_nonneg : 0 ≤ Real.exp M - 1 := sub_nonneg.mpr (Real.one_le_exp hM)
      have hden_le : Real.exp (-(s - t₁)) * (Real.exp M - 1) + 1 ≤ Real.exp M := by
        have h1 := mul_le_mul_of_nonneg_right hexp_le hM_nonneg
        linarith
      have hden_pos : 0 < Real.exp (-(s - t₁)) * (Real.exp M - 1) + 1 := by
        linarith [mul_nonneg (Real.exp_nonneg (-(s - t₁))) hM_nonneg]
      have hinv := one_div_le_one_div_of_le hden_pos hden_le
      rw [one_div, ← Real.exp_neg] at hinv
      exact hinv.trans hbound
    have hIoo_sub : Ioo t₁ s₀ ⊆ Icc t₁ t := fun s hs ↦ ⟨hs.1.le, hs.2.le.trans hs₀_Icc.2⟩
    have hmem_nhds : Icc t₁ t ∈ 𝓝[<] s₀ :=
      mem_of_superset (Ioo_mem_nhdsLT ht₁_lt_s₀) hIoo_sub
    have hle_filt : 𝓝[<] s₀ ≤ 𝓝[Icc t₁ t] s₀ := nhdsWithin_le_iff.mpr hmem_nhds
    have htend : Tendsto G (𝓝[<] s₀) (𝓝 (G s₀)) :=
      (hG_cont s₀ hs₀_Icc).tendsto.mono_left hle_filt
    have hlim_le : Real.exp (-M) ≤ G s₀ :=
      ge_of_tendsto htend (Eventually.mono (Ioo_mem_nhdsLT ht₁_lt_s₀) hlower)
    rw [hs₀_eq] at hlim_le
    exact (Real.exp_pos (-M)).not_ge hlim_le
  exact min_ratio_logistic_lower_bound_of_pos ht hG₁ hG_pos hG_cont hG_diff hG_deriv

end MinRatioBounds

end Papers.arxiv_2305_05529
