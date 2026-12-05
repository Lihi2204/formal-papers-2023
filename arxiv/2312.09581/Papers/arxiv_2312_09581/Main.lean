module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Suvam Pal, Gourab Kumar Sar, Dibakar Ghosh,
   Arnab Pal, "Directional synchrony among self-propelled particles under spatial influence",
   arXiv:2312.09581 (v1), https://arxiv.org/abs/2312.09581. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_09581.Model
public import Papers.arxiv_2312_09581.FokkerPlanck
public import Papers.arxiv_2312_09581.OrderParameter
public import Papers.arxiv_2312_09581.EffectiveCoupling

/-!
# Main Theorems for Directional Synchrony of Self-Propelled Particles (`arXiv:2312.09581v1`)

This module unifies the main analytical results of Pal, Sar, Ghosh, and Pal, *Directional
synchrony among self-propelled particles under spatial influence* (`arXiv:2312.09581v1`):
- Identification of the stationary Fokker–Planck von Mises density (Eq. 17, Appendix A);
- Case I ($\alpha = 0$) self-consistency equation $r = I_1(Kr/D)/I_0(Kr/D)$, critical coupling
  threshold $K_c = 2D$, subcritical uniqueness, and supercritical synchronization (Eqs. 7, 19–20);
- Case II ($\alpha \ne 0$) continuum effective coupling $K^{\mathrm{eff}}(\alpha)$ and critical
  phase boundaries for $\alpha > 0$ and $\alpha < 0$ (Eqs. 23–29, B1–B2);
- Binder's fourth-order cumulant $U_4$ upper bound and saturation criterion (Eq. 31).
-/

namespace Papers.arxiv_2312_09581

open Real Complex MeasureTheory intervalIntegral
open scoped BigOperators

public section

noncomputable section

/-- Definitional bridge showing that `stationaryDensity` in `FokkerPlanck` and `vonMisesDensity`
in `OrderParameter` represent the identical normalized von Mises distribution of Eq. (17). -/
theorem stationaryDensity_eq_vonMisesDensity (κ θ : ℝ) :
    stationaryDensity κ θ = vonMisesDensity κ θ := by
  rw [stationaryDensity_def, vonMisesDensity_def]

/-- Unified Case I ($\alpha = 0$) theorem (Section III.A, Eqs. 10, 17, 19–20):
for positive diffusion $D > 0$ and coupling $K \ge 0$, the von Mises density
$\rho_{\mathrm{st}}(\theta) = \exp(\kappa\cos\theta)/(2\pi I_0(\kappa))$ with $\kappa = Kr/D$
solves the stationary Fokker–Planck equation and normalizes to $1$; the stationary order
parameter integral equals $I_1(\kappa)/I_0(\kappa)$; for $K \le 2D$ only the incoherent state
$r = 0$ is self-consistent; and for $K > 2D$ a synchronized state $r \in (0, 1)$ exists. -/
theorem case_zero_complete_characterization {K D : ℝ} (hD : 0 < D) (hK : 0 ≤ K) :
    (∀ r θ : ℝ,
      steadyFokkerPlanckRes (fun φ ↦ -(K * r * Real.sin φ)) (fun _ ↦ 2 * D)
        (stationaryDensity (K * r / D)) θ = 0) ∧
    (∀ r : ℝ,
      (∫ θ in (0 : ℝ)..(2 * Real.pi), stationaryDensity (K * r / D) θ) = 1 ∧
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (Complex.I * (θ : ℂ)) * (stationaryDensity (K * r / D) θ : ℂ)) =
        (Real.besselIRatio 0 (K * r / D) : ℂ)) ∧
    (K ≤ 2 * D → ∀ r : ℝ, IsSelfConsistentOrderParam K D r → r = 0) ∧
    (2 * D < K → ∃ r ∈ Set.Ioo (0 : ℝ) 1, IsSelfConsistentOrderParam K D r) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r θ
    exact stationaryDensity_solves_fp hD.ne' θ
  · intro r
    refine ⟨stationaryDensity_integral_eq_one _, ?_⟩
    have hfun :
        (fun θ : ℝ ↦ Complex.exp (Complex.I * (θ : ℂ)) * (stationaryDensity (K * r / D) θ : ℂ)) =
        fun θ : ℝ ↦ Complex.exp (Complex.I * (θ : ℂ)) * (vonMisesDensity (K * r / D) θ : ℂ) := by
      ext θ
      rw [stationaryDensity_eq_vonMisesDensity]
    rw [hfun]
    exact integral_cexp_mul_vonMisesDensity (K * r / D)
  · intro hle r hr
    exact eq_zero_of_isSelfConsistentOrderParam_of_le hD hK hle hr
  · intro hgt
    exact exists_pos_isSelfConsistentOrderParam_of_gt hD hgt

/-- Unified Case II ($\alpha \ne 0$) effective coupling theorem (Section III.B, Eqs. 23–24, 28,
and Appendix Eq. B1): closed-form evaluation of the continuum distance-averaged coupling
$K^{\mathrm{eff}}(\alpha)$ across long-range ($\alpha > 0$, $\Delta = 0$) and short-range
($\alpha < 0$, $\Delta > 0$) regimes. -/
theorem case_nonzero_effective_coupling_summary (K L : ℝ) (hL : 0 < L) :
    (∀ α : ℝ, 0 < α →
      effectiveCoupling K α 0 L = (K / (α + 1)) * (L / Real.sqrt 2) ^ α) ∧
    (∀ Δ : ℝ, 0 < Δ → Δ < L / Real.sqrt 2 →
      effectiveCoupling K (-1) Δ L =
        (K / (L / Real.sqrt 2 - Δ)) * Real.log (L / (Real.sqrt 2 * Δ))) ∧
    (∀ α : ℝ, α ≠ -1 → ∀ Δ : ℝ, 0 < Δ → Δ < L / Real.sqrt 2 →
      effectiveCoupling K α Δ L =
        (K / (L / Real.sqrt 2 - Δ)) *
          (((L / Real.sqrt 2) ^ (α + 1) - Δ ^ (α + 1)) / (α + 1))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro α hα
    exact effectiveCoupling_alpha_pos hα hL K
  · intro Δ hΔ hΔL
    exact effectiveCoupling_neg_one hΔ hΔL K
  · intro α hα1 Δ hΔ hΔL
    exact effectiveCoupling_alpha_ne_neg_one hα1 hΔ hΔL K

/-- Unified critical phase boundary summary (Section III.B, Eqs. 26–27, 29, B2, and line 247):
characterizes the critical noise-coupling curves for $\alpha = 1$, $\alpha = 2$, $\alpha = -1$,
and $\alpha = -2$. -/
theorem critical_phase_boundaries_summary (K L η : ℝ) (hL : 0 < L) :
    (IsCriticalTransition K 1 0 L η ↔ η ^ 2 = 3 * Real.sqrt 2 * K * L) ∧
    (IsCriticalTransition K 2 0 L η ↔ η ^ 2 = 2 * K * L ^ 2) ∧
    (∀ Δ : ℝ, 0 < Δ → Δ < L / Real.sqrt 2 →
      (IsCriticalTransition K (-1) Δ L η ↔
        η ^ 2 = (12 * K / (L / Real.sqrt 2 - Δ)) * Real.log (L / (Real.sqrt 2 * Δ)))) ∧
    (Real.sqrt 0.1 < L / Real.sqrt 2 →
      (IsCriticalTransition K (-2) (Real.sqrt 0.1) L η ↔
        η ^ 2 = (12 * K / (L / Real.sqrt 2 - Real.sqrt 0.1)) *
          (1 / Real.sqrt 0.1 - Real.sqrt 2 / L))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact isCriticalTransition_one_iff hL K η
  · exact isCriticalTransition_two_iff hL K η
  · intro Δ hΔ hΔL
    exact isCriticalTransition_neg_one_iff hΔ hΔL K η
  · intro hΔL
    exact isCriticalTransition_neg_two_iff hΔL K η

/-- Unified Binder cumulant summary (Section IV, Eq. 31, lines 302–306): for any non-vanishing
finite ensemble of order parameters $r : \mathrm{Fin}\,M \to \mathbb{R}$ ($M > 0$), $U_4 \le 2/3$
with equality iff $r_m^2$ is constant across the ensemble, while $U_4$ is unbounded below on
$[0, 1]^M$. -/
theorem binder_cumulant_summary :
    (∀ {M : ℕ} (r : Fin M → ℝ), 0 < M → (∃ m, r m ≠ 0) →
      binderCumulant r ≤ 2 / 3 ∧
        (binderCumulant r = 2 / 3 ↔ ∀ m₁ m₂ : Fin M, r m₁ ^ 2 = r m₂ ^ 2)) ∧
    (∀ B : ℝ, ∃ (M : ℕ) (r : Fin M → ℝ),
      0 < M ∧ (∀ m, r m ∈ Set.Icc (0 : ℝ) 1) ∧ (∃ m, r m ≠ 0) ∧ binderCumulant r < B) := by
  refine ⟨?_, ?_⟩
  · intro M r hM hr
    exact ⟨binderCumulant_le_two_thirds hM hr, binderCumulant_eq_two_thirds_iff hM hr⟩
  · exact binderCumulant_unbounded_below

end

end

end Papers.arxiv_2312_09581
