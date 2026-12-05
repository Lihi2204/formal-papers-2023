module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Afaf Ahmima, Abdelfeteh Fareh, "On the time
   behavior of a porous thermoelastic system with only thermal dissipation given by
   Gurtin–Pipkin law", arXiv:2307.04697, https://arxiv.org/abs/2307.04697, DOI:
   https://doi.org/10.1007/s40687-025-00549-z. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_04697.Instability
public import Papers.arxiv_2307_04697.MultiplierBounds

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Exponential Stability (`Theorem \ref{TH3}`) and Complete Dichotomy

Lyapunov Gronwall decay (`\eqref{34}`), density extension to mild solutions, uniform exponential
stability (`Theorem \ref{TH3}`) under $\gamma_g \neq 0$ and $\chi_g = 0$, the concrete non-vacuity
witness on `(stableMedium, expMemoryKernel)`, and the complete necessary-and-sufficient exponential
stability dichotomy combining Sections 4 and 5 for Ahmima and Fareh (`arXiv:2307.04697`),
formalized under standard Lean axioms.

## Main declarations

* Exponential stability (`Theorem \ref{TH3}`): `exists_uniform_energy_exponential_decay`,
  `exists_uniform_paperEnergy_exponential_decay`, `energy_exponential_decay`,
  `paperEnergy_exponential_decay`, `solutionSemigroup_isUniformlyExponentiallyStable`, and the
  concrete witness `stableMedium_isUniformlyExponentiallyStable`.
* Sharp stability dichotomy (combining Theorems `\ref{TH3}` and `\ref{TH4}`):
  `solutionSemigroup_isUniformlyExponentiallyStable_iff`,
  `solutionSemigroup_isUniformlyExponentiallyStable_iff_chiG_eq_zero`,
  `exists_uniform_energy_exponential_decay_iff`,
  `exists_uniform_paperEnergy_exponential_decay_iff`.

## Source correspondence

`Stability_of_a_porous_thermoelastic_system_with_G-P_law.tex`:
* Section 4, Theorem `\ref{TH3}` (`\eqref{34}` and Lyapunov Gronwall argument):
  `exists_uniform_energy_exponential_decay`, `exists_uniform_paperEnergy_exponential_decay`,
  `energy_exponential_decay`, `paperEnergy_exponential_decay`,
  `solutionSemigroup_isUniformlyExponentiallyStable`.
* Introduction (`lines 421–423`), Section 4 (`Theorem \ref{TH3}`), and Section 5
  (`Theorem \ref{TH4}`): `solutionSemigroup_isUniformlyExponentiallyStable_iff`,
  `solutionSemigroup_isUniformlyExponentiallyStable_iff_chiG_eq_zero`.

## Formalization Notes

* In Section 4 (`\eqref{30}`, `\eqref{35}`, `Lemma \ref{40}`, and the Lyapunov equivalence display),
  the proof combines the repaired differential inequalities from `MultiplierBounds` and the sharp
  Lyapunov upper bound `(N + C) E(U)` from `lyapunovFunctional_upper_bound`.
-/

public section

noncomputable section

namespace Papers.arxiv_2307_04697

open Filter MeasureTheory Set TopologicalSpace IntervalSobolev WeightedHistory TauCeti
open TauCeti.Semigroups
open scoped ENNReal InnerProductSpace NNReal Real Topology

section ExponentialStability

variable (P : PorousMedium) (K : MemoryKernel)

private lemma hasDerivWithinAt_of_eq {f g : ℝ → ℝ} {d₁ d₂ : ℝ} {s : Set ℝ} {t : ℝ}
    (hf : HasDerivWithinAt f d₁ s t) (hfg : ∀ τ, f τ = g τ) (hd : d₁ = d₂) :
    HasDerivWithinAt g d₂ s t := by
  have heq : f = g := funext hfg
  rwa [heq, hd] at hf

private lemma norm_psi_coe_sq {P : PorousMedium} {K : MemoryKernel} (U : EnergySpace P K) :
    ‖(U.psi : L2ZeroPi)‖ ^ 2 = ‖U.psi‖ ^ 2 := rfl

private lemma energy_le_quadSum (U : EnergySpace P K) :
    let C_E := (1 / 2 : ℝ) *
      max (max 1 (P.ξ - P.b ^ 2 / P.μ)) (max (max P.ρ P.J) (max P.α P.c))
    0 < C_E ∧
      energy U ≤ C_E *
        (‖Real.sqrt P.μ • DirichletH1.gradientL U.u +
            (P.b / Real.sqrt P.μ) • H1ZeroMean.valueL U.phi‖ ^ 2 +
          ‖H1ZeroMean.valueL U.phi‖ ^ 2 + ‖H1ZeroMean.gradientL U.phi‖ ^ 2 +
          ‖U.v‖ ^ 2 + ‖U.psi‖ ^ 2 + ‖U.theta‖ ^ 2 + ‖U.eta‖ ^ 2) := by
  intro C_E
  let K₀ := max (max 1 (P.ξ - P.b ^ 2 / P.μ)) (max (max P.ρ P.J) (max P.α P.c))
  have h1_le : (1 : ℝ) ≤ K₀ := le_trans (le_max_left _ _) (le_max_left _ _)
  have hxi_le : P.ξ - P.b ^ 2 / P.μ ≤ K₀ := le_trans (le_max_right _ _) (le_max_left _ _)
  have hρ_le : P.ρ ≤ K₀ :=
    le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
  have hJ_le : P.J ≤ K₀ :=
    le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
  have hα_le : P.α ≤ K₀ :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hc_le : P.c ≤ K₀ :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  refine ⟨by dsimp [C_E, K₀]; positivity, ?_⟩
  have hm := mechanical_energy_identity P (DirichletH1.gradientL U.u) (H1ZeroMean.valueL U.phi)
  have he := energy_eq_explicit U
  rw [norm_psi_coe_sq U] at he
  let nS := ‖Real.sqrt P.μ • DirichletH1.gradientL U.u +
    (P.b / Real.sqrt P.μ) • H1ZeroMean.valueL U.phi‖ ^ 2
  let npv := ‖H1ZeroMean.valueL U.phi‖ ^ 2
  let npg := ‖H1ZeroMean.gradientL U.phi‖ ^ 2
  let nv := ‖U.v‖ ^ 2
  let npsi := ‖U.psi‖ ^ 2
  let nth := ‖U.theta‖ ^ 2
  let neta := ‖U.eta‖ ^ 2
  have he2 : 2 * energy U = nS + (P.ξ - P.b ^ 2 / P.μ) * npv +
      P.α * npg + P.ρ * nv + P.J * npsi + P.c * nth + neta := by
    dsimp [nS, npv, npg, nv, npsi, nth, neta] at *; linarith
  have hsum : nS + (P.ξ - P.b ^ 2 / P.μ) * npv +
      P.α * npg + P.ρ * nv + P.J * npsi + P.c * nth + neta ≤
      K₀ * (nS + npv + npg + nv + npsi + nth + neta) := by
    have b1 := mul_le_mul_of_nonneg_right h1_le (sq_nonneg _ : 0 ≤ nS)
    have b2 := mul_le_mul_of_nonneg_right hxi_le (sq_nonneg _ : 0 ≤ npv)
    have b3 := mul_le_mul_of_nonneg_right hα_le (sq_nonneg _ : 0 ≤ npg)
    have b4 := mul_le_mul_of_nonneg_right hρ_le (sq_nonneg _ : 0 ≤ nv)
    have b5 := mul_le_mul_of_nonneg_right hJ_le (sq_nonneg _ : 0 ≤ npsi)
    have b6 := mul_le_mul_of_nonneg_right hc_le (sq_nonneg _ : 0 ≤ nth)
    have b7 := mul_le_mul_of_nonneg_right h1_le (sq_nonneg _ : 0 ≤ neta)
    dsimp [nS, npv, npg, nv, npsi, nth, neta] at b1 b2 b3 b4 b5 b6 b7
    nlinarith
  have hdiv : energy U ≤ (1 / 2 : ℝ) * (K₀ * (nS + npv + npg + nv + npsi + nth + neta)) := by
    linarith
  exact hdiv.trans_eq (by dsimp [C_E, K₀, nS, npv, npg, nv, npsi, nth, neta]; ring)

private lemma f1_deriv_mono {dF₁ c nth neta ε₁ npsi M₁ M Jint : ℝ}
    (hb : dF₁ ≤ -c * nth - neta + ε₁ * npsi - M₁ * (1 + 1 / ε₁) * Jint)
    (hM : M₁ ≤ M) (hε : 0 ≤ ε₁) (hJ : Jint ≤ 0) :
    dF₁ ≤ -c * nth - neta + ε₁ * npsi - M * (1 + 1 / ε₁) * Jint := by
  have h1 : M₁ * (1 + 1 / ε₁) ≤ M * (1 + 1 / ε₁) :=
    mul_le_mul_of_nonneg_right hM (by positivity)
  have h2 : M * (1 + 1 / ε₁) * Jint ≤ M₁ * (1 + 1 / ε₁) * Jint :=
    mul_le_mul_of_nonpos_right h1 hJ
  linarith

private lemma f2_deriv_mono {dF₂ J2 npsi M₂ M Jint ε₂ nth nS npv npg : ℝ}
    (hb : dF₂ ≤ -J2 * npsi - M₂ * Jint + M₂ * (1 + 1 / ε₂) * nth +
      ε₂ * nS + ε₂ * npv + ε₂ * npg)
    (hM : M₂ ≤ M) (hε : 0 ≤ ε₂) (hJ : Jint ≤ 0) (hnth : 0 ≤ nth) :
    dF₂ ≤ -J2 * npsi - M * Jint + M * (1 + 1 / ε₂) * nth +
      ε₂ * nS + ε₂ * npv + ε₂ * npg := by
  have h1 : M * Jint ≤ M₂ * Jint := mul_le_mul_of_nonpos_right hM hJ
  have h2 : M₂ * (1 + 1 / ε₂) * nth ≤ M * (1 + 1 / ε₂) * nth :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hM (by positivity)) hnth
  linarith

private lemma f3_deriv_mono {dF₃ nS cnpv apg M₃ M ε₃ npsi nv nth Jint : ℝ}
    (hb : dF₃ ≤ -(1 / 2) * nS - cnpv - apg + M₃ * (1 + 1 / ε₃) * npsi +
      ε₃ * nv + M₃ * nth - M₃ * (1 + ε₃) * Jint)
    (hM : M₃ ≤ M) (hε : 0 ≤ ε₃) (hnpsi : 0 ≤ npsi) (hnth : 0 ≤ nth) (hJ : Jint ≤ 0) :
    dF₃ ≤ -(1 / 2) * nS - cnpv - apg + M * (1 + 1 / ε₃) * npsi +
      ε₃ * nv + M * nth - M * (1 + ε₃) * Jint := by
  have h1 : M₃ * (1 + 1 / ε₃) * npsi ≤ M * (1 + 1 / ε₃) * npsi :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hM (by positivity)) hnpsi
  have h2 : M₃ * nth ≤ M * nth := mul_le_mul_of_nonneg_right hM hnth
  have h3 : M * (1 + ε₃) * Jint ≤ M₃ * (1 + ε₃) * Jint :=
    mul_le_mul_of_nonpos_right (mul_le_mul_of_nonneg_right hM (by positivity)) hJ
  linarith

private lemma f4_deriv_mono {dF₄ mr nv nS M₄ M npsi : ℝ}
    (hb : dF₄ ≤ mr * nv + nS + M₄ * npsi) (hM : M₄ ≤ M) (hnpsi : 0 ≤ npsi) :
    dF₄ ≤ mr * nv + nS + M * npsi := by
  have h1 : M₄ * npsi ≤ M * npsi := mul_le_mul_of_nonneg_right hM hnpsi
  linarith

private lemma lyapunov_dL_ineq
    {M w₃ ε₁ ε₂ ε₃ N₁ K_psi ϖ N lam C_E ω : ℝ}
    {dF₁ dF₂ dF₃ dF₄ Jint nS npv npg nv npsi nth neta Lτ Eτ : ℝ}
    (hN₁_pos : 0 < N₁) (hε₂_pos : 0 < ε₂) (hw₃_pos : 0 < w₃)
    (hN_lam : 0 ≤ N / 2 - lam) (hJ_nonpos : Jint ≤ 0)
    (hS_nn : 0 ≤ nS) (hpv_nn : 0 ≤ npv) (hpg_nn : 0 ≤ npg) (hv_nn : 0 ≤ nv)
    (hpsi_nn : 0 ≤ npsi) (hth_nn : 0 ≤ nth) (heta_nn : 0 ≤ neta)
    (hbF₁ : dF₁ ≤ -P.c * nth - neta + ε₁ * npsi - M * (1 + 1 / ε₁) * Jint)
    (hbF₂ : dF₂ ≤ -(P.J / 2) * npsi - M * Jint + M * (1 + 1 / ε₂) * nth +
        ε₂ * nS + ε₂ * npv + ε₂ * npg)
    (hbF₃ : dF₃ ≤ -(1 / 2) * nS - (P.ξ - P.b ^ 2 / P.μ) * npv - (P.α / 2) * npg +
        M * (1 + 1 / ε₃) * npsi + ε₃ * nv + M * nth - M * (1 + ε₃) * Jint)
    (hbF₄ : dF₄ ≤ -(P.ρ / 2) * nv + nS + M * npsi)
    (hc_S : -(w₃ * (1 / 2) - 2) ≤ -1) (hc_pv : -(w₃ * (P.ξ - P.b ^ 2 / P.μ) - 1) ≤ -1)
    (hc_pg : -(w₃ * (P.α / 2) - 1) ≤ -1) (hc_v : w₃ * ε₃ - P.ρ / 2 = -(P.ρ / 4))
    (hc_psi : -(1 / ε₂) * (P.J / 2) + N₁ * ε₁ + w₃ * M * (1 + 1 / ε₃) + M = -(K_psi / 2))
    (hc_th : -N₁ * P.c + (1 / ε₂) * (M * (1 + 1 / ε₂)) + w₃ * M = -1)
    (hlam_eq : lam = N₁ * M * (1 + 1 / ε₁) + M / ε₂ + w₃ * M * (1 + ε₃))
    (hϖ_1 : ϖ ≤ 1) (hϖ_ρ : ϖ ≤ P.ρ / 4) (hϖ_psi : ϖ ≤ K_psi / 2) (hϖ_N1 : ϖ ≤ N₁)
    (hE_le_Q : (ϖ / C_E) * Eτ ≤ ϖ * (nS + npv + npg + nv + npsi + nth + neta))
    (hL_le_E : ω * Lτ ≤ (ϖ / C_E) * Eτ) :
    (N / 2) * Jint + (N₁ * dF₁ + (1 / ε₂) * dF₂ + w₃ * dF₃ + dF₄) ≤ -ω * Lτ := by
  have c1 := mul_le_mul_of_nonneg_left hbF₁ hN₁_pos.le
  have c2 := mul_le_mul_of_nonneg_left hbF₂ (div_pos one_pos hε₂_pos).le
  have c3 := mul_le_mul_of_nonneg_left hbF₃ hw₃_pos.le
  have hε₂_cancel : (1 / ε₂) * (-(P.J / 2) * npsi - M * Jint + M * (1 + 1 / ε₂) * nth +
      ε₂ * nS + ε₂ * npv + ε₂ * npg) =
      -((1 / ε₂) * (P.J / 2)) * npsi - (M / ε₂) * Jint +
        ((1 / ε₂) * (M * (1 + 1 / ε₂))) * nth + nS + npv + npg := by
    field_simp [hε₂_pos.ne']
  rw [hε₂_cancel] at c2
  have hS_term : (2 - w₃ * (1 / 2)) * nS ≤ -ϖ * nS := by
    have h1 : 2 - w₃ * (1 / 2) ≤ -1 := by linarith
    exact mul_le_mul_of_nonneg_right (h1.trans (by linarith)) hS_nn
  have hpv_term : (1 - w₃ * (P.ξ - P.b ^ 2 / P.μ)) * npv ≤ -ϖ * npv := by
    have h1 : 1 - w₃ * (P.ξ - P.b ^ 2 / P.μ) ≤ -1 := by linarith
    exact mul_le_mul_of_nonneg_right (h1.trans (by linarith)) hpv_nn
  have hpg_term : (1 - w₃ * (P.α / 2)) * npg ≤ -ϖ * npg := by
    have h1 : 1 - w₃ * (P.α / 2) ≤ -1 := by linarith
    exact mul_le_mul_of_nonneg_right (h1.trans (by linarith)) hpg_nn
  have hv_term : (w₃ * ε₃ - P.ρ / 2) * nv ≤ -ϖ * nv :=
    mul_le_mul_of_nonneg_right (by linarith) hv_nn
  have hpsi_term : (N₁ * ε₁ - (1 / ε₂) * (P.J / 2) + w₃ * (M * (1 + 1 / ε₃)) + M) * npsi ≤
      -ϖ * npsi :=
    mul_le_mul_of_nonneg_right (by linarith) hpsi_nn
  have hth_term : (-N₁ * P.c + (1 / ε₂) * (M * (1 + 1 / ε₂)) + w₃ * M) * nth ≤ -ϖ * nth :=
    mul_le_mul_of_nonneg_right (by linarith) hth_nn
  have heta_term : (-N₁) * neta ≤ -ϖ * neta :=
    mul_le_mul_of_nonneg_right (by linarith) heta_nn
  have hJ_term : (N / 2 - lam) * Jint ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hN_lam hJ_nonpos
  have hcomb_eq : (N / 2) * Jint + (N₁ * (-P.c * nth - neta + ε₁ * npsi - M * (1 + 1 / ε₁) * Jint) +
      (-((1 / ε₂) * (P.J / 2)) * npsi - (M / ε₂) * Jint +
        ((1 / ε₂) * (M * (1 + 1 / ε₂))) * nth + nS + npv + npg) +
      w₃ * (-(1 / 2) * nS - (P.ξ - P.b ^ 2 / P.μ) * npv - (P.α / 2) * npg +
        M * (1 + 1 / ε₃) * npsi + ε₃ * nv + M * nth - M * (1 + ε₃) * Jint) +
      (-(P.ρ / 2) * nv + nS + M * npsi)) =
      (2 - w₃ * (1 / 2)) * nS + (1 - w₃ * (P.ξ - P.b ^ 2 / P.μ)) * npv +
      (1 - w₃ * (P.α / 2)) * npg + (w₃ * ε₃ - P.ρ / 2) * nv +
      (N₁ * ε₁ - (1 / ε₂) * (P.J / 2) + w₃ * (M * (1 + 1 / ε₃)) + M) * npsi +
      (-N₁ * P.c + (1 / ε₂) * (M * (1 + 1 / ε₂)) + w₃ * M) * nth + (-N₁) * neta +
      (N / 2 - lam) * Jint := by
    rw [hlam_eq]; ring
  linarith [c1, c2, c3, hbF₄, hcomb_eq, hS_term, hpv_term, hpg_term, hv_term, hpsi_term,
    hth_term, heta_term, hJ_term, hE_le_Q, hL_le_E]

private lemma exp_mul_lyapunov_deriv_nonpos {e ω Lτ dL : ℝ} (he : 0 ≤ e) (hd : dL ≤ -ω * Lτ) :
    e * ω * Lτ + e * dL ≤ 0 := by
  have h := mul_le_mul_of_nonneg_left hd he
  linarith

private lemma energy_le_of_exp_lyapunov_bound {N C Et Lt E0 ω t : ℝ} (hNC : 0 < N - C)
    (hlow : (N - C) * Et ≤ Lt) (hexp_bound : Real.exp (ω * t) * Lt ≤ (N + C) * E0) :
    Et ≤ ((N + C) / (N - C)) * E0 * Real.exp (-ω * t) := by
  have h1 : Real.exp (ω * t) * ((N - C) * Et) ≤ (N + C) * E0 :=
    (mul_le_mul_of_nonneg_left hlow (Real.exp_pos _).le).trans hexp_bound
  have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-ω * t)).le
  have hexp_cancel :
      Real.exp (-ω * t) * (Real.exp (ω * t) * ((N - C) * Et)) = (N - C) * Et := by
    rw [← mul_assoc, ← Real.exp_add]
    have hz : -ω * t + ω * t = 0 := by ring
    rw [hz, Real.exp_zero, one_mul]
  rw [hexp_cancel] at h2
  have hdiv : Et ≤ (Real.exp (-ω * t) * ((N + C) * E0)) / (N - C) :=
    (le_div_iff₀' hNC).2 (by linarith)
  exact hdiv.trans_eq (by ring)

private lemma exists_classical_energy_exponential_decay
    (hγ : gammaG P K ≠ 0) (hχ : chiG P K = 0) :
    ∃ M > 0, ∃ ω > 0, ∀ U₀ ∈ (systemOperator P K).domain, ∀ t ≥ 0,
      energy ((solutionSemigroup P K).toStronglyContinuousSemigroup.realOperator t U₀) ≤
        M * energy U₀ * Real.exp (-ω * t) := by
  obtain ⟨M₁, hM₁_pos, hF₁⟩ := exists_functionalF1_deriv_le P K
  obtain ⟨M₂, hM₂_pos, hF₂⟩ := exists_functionalF2_deriv_le P K
  obtain ⟨M₃, hM₃_pos, hF₃⟩ := exists_functionalF3_deriv_le P K hγ hχ
  obtain ⟨M₄, hM₄_pos, hF₄⟩ := exists_functionalF4_deriv_le P K
  let M := max (max M₁ M₂) (max M₃ M₄)
  have hM_pos : 0 < M := lt_of_lt_of_le hM₁_pos (le_trans (le_max_left _ _) (le_max_left _ _))
  have hM₁ : M₁ ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
  have hM₂ : M₂ ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
  have hM₃ : M₃ ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have hM₄ : M₄ ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
  let ε₃ := min (P.ρ / 24) (min (P.ρ * P.α / 16) ((P.ξ - P.b ^ 2 / P.μ) * P.ρ / 8))
  have hε₃_pos : 0 < ε₃ := lt_min (by linarith [P.hρ])
    (lt_min (div_pos (mul_pos P.hρ P.hα) (by norm_num))
      (div_pos (mul_pos P.xi_sub_sq_div_mu_pos P.hρ) (by norm_num)))
  let w₃ := P.ρ / (4 * ε₃)
  have hw₃_pos : 0 < w₃ := div_pos P.hρ (by positivity)
  let K_psi := M * (w₃ * (1 + 1 / ε₃) + 1)
  have hK_psi_pos : 0 < K_psi := by dsimp [K_psi]; positivity
  let ε₂ := P.J / (4 * K_psi)
  have hε₂_pos : 0 < ε₂ := div_pos P.hJ (by positivity)
  let N₁ := (M * (1 + 1 / ε₂) / ε₂ + M * w₃ + 1) / P.c
  have hN₁_pos : 0 < N₁ := div_pos (by positivity) P.hc
  let ε₁ := K_psi / (2 * N₁)
  have hε₁_pos : 0 < ε₁ := div_pos hK_psi_pos (by positivity)
  obtain ⟨C, hC_pos, hC⟩ := abs_lyapunovPerturbation_le_energy P K N₁ ε₂ ε₃
  let lam := N₁ * M * (1 + 1 / ε₁) + M / ε₂ + w₃ * M * (1 + ε₃)
  have hlam_pos : 0 < lam := by dsimp [lam]; positivity
  let N := max (C + 1) (2 * lam)
  have hNC_ge_one : 1 ≤ N - C := by dsimp [N]; linarith [le_max_left (C + 1) (2 * lam)]
  have hNC_pos : 0 < N - C := lt_of_lt_of_le one_pos hNC_ge_one
  have hN_pos : 0 < N := by linarith
  have hNPC_pos : 0 < N + C := by linarith
  have hN_lam : 0 ≤ N / 2 - lam := by dsimp [N]; linarith [le_max_right (C + 1) (2 * lam)]
  let ϖ := min (min 1 (P.ρ / 4)) (min (K_psi / 2) N₁)
  have hϖ_pos : 0 < ϖ := lt_min (lt_min one_pos (by linarith [P.hρ]))
    (lt_min (half_pos hK_psi_pos) hN₁_pos)
  let C_E := (1 / 2 : ℝ) *
    max (max 1 (P.ξ - P.b ^ 2 / P.μ)) (max (max P.ρ P.J) (max P.α P.c))
  have hCE_pos : 0 < C_E := (energy_le_quadSum P K 0).1
  let ω := ϖ / (C_E * (N + C))
  have hω_pos : 0 < ω := div_pos hϖ_pos (mul_pos hCE_pos hNPC_pos)
  refine ⟨(N + C) / (N - C), div_pos hNPC_pos hNC_pos, ω, hω_pos, fun U₀ hU₀ t ht ↦ ?_⟩
  let S := (solutionSemigroup P K).toStronglyContinuousSemigroup
  let U := fun τ ↦ S.realOperator τ U₀
  let L := fun τ ↦ lyapunovFunctional P K N N₁ ε₂ ε₃ (U τ)
  have hL_deriv : ∀ τ ≥ 0, ∃ dL, HasDerivWithinAt L dL (Ici 0) τ ∧ dL ≤ -ω * L τ := by
    intro τ hτ
    obtain ⟨hEd, hE_nonpos⟩ := hasDerivWithinAt_energy_dissipation P K hU₀ hτ
    obtain ⟨dF₁, hdF₁, hbF₁⟩ := hF₁ ε₁ hε₁_pos U₀ hU₀ τ hτ
    obtain ⟨dF₂, hdF₂, hbF₂⟩ := hF₂ ε₂ hε₂_pos U₀ hU₀ τ hτ
    obtain ⟨dF₃, hdF₃, hbF₃⟩ := hF₃ ε₃ hε₃_pos U₀ hU₀ τ hτ
    obtain ⟨dF₄, hdF₄, hbF₄⟩ := hF₄ U₀ hU₀ τ hτ
    let Jint := ∫ s in Ioi 0, K.κ' s * ‖DirichletH1.gradientL ((U τ).eta s)‖ ^ 2
    let dL := (N / 2) * Jint + (N₁ * dF₁ + (1 / ε₂) * dF₂ + w₃ * dF₃ + dF₄)
    have hdK := (((hdF₁.const_mul N₁).fun_add (hdF₂.const_mul (1 / ε₂))).fun_add
      (hdF₃.const_mul w₃)).fun_add hdF₄
    have hdL : HasDerivWithinAt L dL (Ici 0) τ := by
      have h0 := (hEd.const_mul N).fun_add hdK
      refine hasDerivWithinAt_of_eq h0 (fun s ↦ ?_) (by dsimp [dL, Jint]; ring)
      dsimp only [L, w₃]
      rw [lyapunovFunctional_def, lyapunovPerturbation_def]
    refine ⟨dL, hdL, ?_⟩
    have hJ_nonpos : Jint ≤ 0 := nonpos_of_mul_nonpos_right hE_nonpos (by norm_num)
    let nS := ‖Real.sqrt P.μ • DirichletH1.gradientL (U τ).u +
      (P.b / Real.sqrt P.μ) • H1ZeroMean.valueL (U τ).phi‖ ^ 2
    let npv := ‖H1ZeroMean.valueL (U τ).phi‖ ^ 2
    let npg := ‖H1ZeroMean.gradientL (U τ).phi‖ ^ 2
    let nv := ‖(U τ).v‖ ^ 2
    let npsi := ‖(U τ).psi‖ ^ 2
    let nth := ‖(U τ).theta‖ ^ 2
    let neta := ‖(U τ).eta‖ ^ 2
    have hbF₁' : dF₁ ≤ -P.c * nth - neta + ε₁ * npsi - M * (1 + 1 / ε₁) * Jint :=
      f1_deriv_mono hbF₁ hM₁ hε₁_pos.le hJ_nonpos
    have hbF₂' : dF₂ ≤ -(P.J / 2) * npsi - M * Jint + M * (1 + 1 / ε₂) * nth +
        ε₂ * nS + ε₂ * npv + ε₂ * npg :=
      f2_deriv_mono hbF₂ hM₂ hε₂_pos.le hJ_nonpos (sq_nonneg _)
    have hbF₃' : dF₃ ≤ -(1 / 2) * nS - (P.ξ - P.b ^ 2 / P.μ) * npv - (P.α / 2) * npg +
        M * (1 + 1 / ε₃) * npsi + ε₃ * nv + M * nth - M * (1 + ε₃) * Jint :=
      f3_deriv_mono hbF₃ hM₃ hε₃_pos.le (sq_nonneg _) (sq_nonneg _) hJ_nonpos
    have hbF₄' : dF₄ ≤ -(P.ρ / 2) * nv + nS + M * npsi :=
      f4_deriv_mono hbF₄ hM₄ (sq_nonneg _)
    have hc_S : -(w₃ * (1 / 2) - 2) ≤ -1 := by
      have hε : ε₃ ≤ P.ρ / 24 := min_le_left _ _
      have hw : 6 ≤ w₃ := by dsimp [w₃]; rw [le_div_iff₀ (by positivity)]; linarith
      linarith
    have hc_pv : -(w₃ * (P.ξ - P.b ^ 2 / P.μ) - 1) ≤ -1 := by
      have hε : ε₃ ≤ (P.ξ - P.b ^ 2 / P.μ) * P.ρ / 8 :=
        le_trans (min_le_right _ _) (min_le_right _ _)
      have hw : 2 ≤ w₃ * (P.ξ - P.b ^ 2 / P.μ) := by
        dsimp [w₃]; rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; linarith
      linarith
    have hc_pg : -(w₃ * (P.α / 2) - 1) ≤ -1 := by
      have hε : ε₃ ≤ P.ρ * P.α / 16 := le_trans (min_le_right _ _) (min_le_left _ _)
      have hw : 4 ≤ w₃ * P.α := by
        dsimp [w₃]; rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; linarith
      linarith
    have hc_v : w₃ * ε₃ - P.ρ / 2 = -(P.ρ / 4) := by
      dsimp [w₃]; field_simp [hε₃_pos.ne']; ring
    have hc_psi : -(1 / ε₂) * (P.J / 2) + N₁ * ε₁ + w₃ * M * (1 + 1 / ε₃) + M = -(K_psi / 2) := by
      have h1 : (1 / ε₂) * (P.J / 2) = 2 * K_psi := by
        dsimp [ε₂]; field_simp [P.hJ.ne', hK_psi_pos.ne']; ring
      have h2 : N₁ * ε₁ = K_psi / 2 := by dsimp [ε₁]; field_simp [hN₁_pos.ne']
      rw [neg_mul, h1, h2]; dsimp [K_psi]; ring
    have hc_th : -N₁ * P.c + (1 / ε₂) * (M * (1 + 1 / ε₂)) + w₃ * M = -1 := by
      dsimp [N₁]; field_simp [P.hc.ne']; ring
    have hϖ_1 : ϖ ≤ 1 := le_trans (min_le_left _ _) (min_le_left _ _)
    have hϖ_ρ : ϖ ≤ P.ρ / 4 := le_trans (min_le_left _ _) (min_le_right _ _)
    have hϖ_psi : ϖ ≤ K_psi / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
    have hϖ_N1 : ϖ ≤ N₁ := le_trans (min_le_right _ _) (min_le_right _ _)
    have hQ := (energy_le_quadSum P K (U τ)).2
    have hE_le_Q : (ϖ / C_E) * energy (U τ) ≤ ϖ * (nS + npv + npg + nv + npsi + nth + neta) :=
      (mul_le_mul_of_nonneg_left hQ (div_pos hϖ_pos hCE_pos).le).trans_eq
        (by dsimp only [C_E, nS, npv, npg, nv, npsi, nth, neta]; field_simp [hCE_pos.ne'])
    have hL_up : L τ ≤ (N + C) * energy (U τ) := lyapunovFunctional_upper_bound P K hC (U τ)
    have hL_le_E : ω * L τ ≤ (ϖ / C_E) * energy (U τ) :=
      (mul_le_mul_of_nonneg_left hL_up hω_pos.le).trans_eq
        (by dsimp [ω]; field_simp [hCE_pos.ne', hNPC_pos.ne'])
    exact lyapunov_dL_ineq P hN₁_pos hε₂_pos hw₃_pos hN_lam hJ_nonpos
      (sq_nonneg _) (sq_nonneg _) (sq_nonneg _) (sq_nonneg _) (sq_nonneg _) (sq_nonneg _)
      (sq_nonneg _) hbF₁' hbF₂' hbF₃' hbF₄' hc_S hc_pv hc_pg hc_v hc_psi hc_th rfl
      hϖ_1 hϖ_ρ hϖ_psi hϖ_N1 hE_le_Q hL_le_E
  let g : ℝ → ℝ := fun τ ↦ Real.exp (ω * τ) * L τ
  have hg_deriv : ∀ τ ≥ 0, ∃ dg, HasDerivWithinAt g dg (Ici 0) τ ∧ dg ≤ 0 := by
    intro τ hτ
    obtain ⟨dL, hdL, hdL_le⟩ := hL_deriv τ hτ
    have hexp : HasDerivWithinAt (fun s ↦ Real.exp (ω * s)) (Real.exp (ω * τ) * ω) (Ici 0) τ := by
      have h1 : HasDerivAt (fun s ↦ ω * s) ω τ := by simpa using (hasDerivAt_id τ).const_mul ω
      exact h1.exp.hasDerivWithinAt
    exact ⟨_, hexp.mul hdL, exp_mul_lyapunov_deriv_nonpos (Real.exp_pos _).le hdL_le⟩
  have hg_anti : AntitoneOn g (Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) ?_ ?_ ?_
    · refine fun τ hτ ↦ ((hg_deriv τ hτ).choose_spec.1.continuousWithinAt)
    · intro τ hτ
      rw [interior_Ici] at hτ
      exact ((hg_deriv τ (le_of_lt hτ)).choose_spec.1.hasDerivAt
        (Ici_mem_nhds hτ)).differentiableAt.differentiableWithinAt
    · intro τ hτ
      rw [interior_Ici] at hτ
      obtain ⟨dg, hdg, hdg_le⟩ := hg_deriv τ (le_of_lt hτ)
      rw [(hdg.hasDerivAt (Ici_mem_nhds hτ)).deriv]
      exact hdg_le
  have hgt_le : g t ≤ g 0 := hg_anti (le_rfl : (0 : ℝ) ∈ Ici 0) ht ht
  have hU0 : U 0 = U₀ := (well_posedness_classical P K hU₀).2.1
  have hg0 : g 0 ≤ (N + C) * energy U₀ := by
    dsimp [g, L]; rw [mul_zero, Real.exp_zero, one_mul, hU0]
    exact lyapunovFunctional_upper_bound P K hC U₀
  exact energy_le_of_exp_lyapunov_bound hNC_pos
    (lyapunovFunctional_lower_bound P K hC (U t)) (hgt_le.trans hg0)

/-- **Theorem `\ref{TH3}` (uniform normalized energy decay):** if $\gamma_g \neq 0$ and
$\chi_g = 0$, there exist uniform constants $M > 0$ and $\omega > 0$ (independent of $U_0$) such
that $E(S(t) U_0) \le M E(U_0) e^{-\omega t}$ for every mild or classical initial state
$U_0 \in \mathcal{H}$ and all $t \ge 0$. -/
theorem exists_uniform_energy_exponential_decay (hγ : gammaG P K ≠ 0) (hχ : chiG P K = 0) :
    ∃ M > 0, ∃ ω > 0, ∀ U₀ : EnergySpace P K, ∀ t ≥ 0,
      energy ((solutionSemigroup P K).toStronglyContinuousSemigroup.realOperator t U₀) ≤
        M * energy U₀ * Real.exp (-ω * t) := by
  obtain ⟨M, hM_pos, ω, hω_pos, hcl⟩ := exists_classical_energy_exponential_decay P K hγ hχ
  refine ⟨M, hM_pos, ω, hω_pos, fun U₀ t ht ↦ ?_⟩
  let S := (solutionSemigroup P K).toStronglyContinuousSemigroup
  let f : EnergySpace P K → ℝ := fun V ↦ energy (S.realOperator t V)
  let g : EnergySpace P K → ℝ := fun V ↦ M * energy V * Real.exp (-ω * t)
  have hf_cont : Continuous f := by
    dsimp [f]; simp_rw [energy_def]
    exact continuous_const.mul (((S.realOperator t).continuous.norm).pow 2)
  have hg_cont : Continuous g := by
    dsimp [g]; simp_rw [energy_def]
    exact (continuous_const.mul (continuous_const.mul (continuous_norm.pow 2))).mul continuous_const
  have hclosed : IsClosed {V : EnergySpace P K | f V ≤ g V} := isClosed_le hf_cont hg_cont
  have hsub : ((systemOperator P K).domain : Set (EnergySpace P K)) ⊆ {V | f V ≤ g V} :=
    fun V hV ↦ hcl V hV t ht
  have hmem : U₀ ∈ {V : EnergySpace P K | f V ≤ g V} := by
    have hcl_sub := closure_minimal hsub hclosed
    rw [(dense_systemDomain P K).closure_eq] at hcl_sub
    exact hcl_sub (mem_univ U₀)
  exact hmem

/-- **Theorem `\ref{TH3}` (uniform literal paper-energy decay):** if $\gamma_g \neq 0$ and
$\chi_g = 0$, there exist uniform constants $M > 0$ and $\omega > 0$ such that
$E_{\mathrm{paper}}(S(t) U_0) \le M E_{\mathrm{paper}}(U_0) e^{-\omega t}$ for every
$U_0 \in \mathcal{H}$ and all $t \ge 0$. -/
theorem exists_uniform_paperEnergy_exponential_decay (hγ : gammaG P K ≠ 0) (hχ : chiG P K = 0) :
    ∃ M > 0, ∃ ω > 0, ∀ U₀ : EnergySpace P K, ∀ t ≥ 0,
      paperEnergy ((solutionSemigroup P K).toStronglyContinuousSemigroup.realOperator t U₀) ≤
        M * paperEnergy U₀ * Real.exp (-ω * t) := by
  obtain ⟨M, hM_pos, ω, hω_pos, hdec⟩ := exists_uniform_energy_exponential_decay P K hγ hχ
  refine ⟨2 * M, by positivity, ω, hω_pos, fun U₀ t ht ↦ ?_⟩
  let S := (solutionSemigroup P K).toStronglyContinuousSemigroup
  calc paperEnergy (S.realOperator t U₀)
      ≤ 2 * energy (S.realOperator t U₀) := paperEnergy_le_two_mul_energy _
    _ ≤ 2 * (M * energy U₀ * Real.exp (-ω * t)) :=
        mul_le_mul_of_nonneg_left (hdec U₀ t ht) zero_le_two
    _ ≤ 2 * (M * paperEnergy U₀ * Real.exp (-ω * t)) := by
        have he := energy_le_paperEnergy U₀
        have hexp := (Real.exp_pos (-ω * t)).le
        nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he hM_pos.le) hexp]
    _ = (2 * M) * paperEnergy U₀ * Real.exp (-ω * t) := by ring

/-- **Theorem `\ref{TH3}` (literal statement for normalized `energy`):** if $\gamma_g \neq 0$ and
$\chi_g = 0$, then for every initial state $U_0 \in \mathcal{H}$ there exist positive constants
$\sigma, \omega > 0$ such that $E(S(t) U_0) \le \sigma e^{-\omega t}$ for all $t \ge 0$. -/
theorem energy_exponential_decay (hγ : gammaG P K ≠ 0) (hχ : chiG P K = 0)
    (U₀ : EnergySpace P K) :
    ∃ σ > 0, ∃ ω > 0, ∀ t ≥ 0,
      energy ((solutionSemigroup P K).toStronglyContinuousSemigroup.realOperator t U₀) ≤
        σ * Real.exp (-ω * t) := by
  obtain ⟨M, hM_pos, ω, hω_pos, hdec⟩ := exists_uniform_energy_exponential_decay P K hγ hχ
  refine ⟨M * energy U₀ + 1, by positivity [energy_nonneg U₀], ω, hω_pos, fun t ht ↦ ?_⟩
  calc energy ((solutionSemigroup P K).toStronglyContinuousSemigroup.realOperator t U₀)
      ≤ M * energy U₀ * Real.exp (-ω * t) := hdec U₀ t ht
    _ ≤ (M * energy U₀ + 1) * Real.exp (-ω * t) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le

/-- **Theorem `\ref{TH3}` (literal statement for `paperEnergy`):** if $\gamma_g \neq 0$ and
$\chi_g = 0$, then for every initial state $U_0 \in \mathcal{H}$ there exist positive constants
$\sigma, \omega > 0$ such that $E_{\mathrm{paper}}(S(t) U_0) \le \sigma e^{-\omega t}$ for all
$t \ge 0$. -/
theorem paperEnergy_exponential_decay (hγ : gammaG P K ≠ 0) (hχ : chiG P K = 0)
    (U₀ : EnergySpace P K) :
    ∃ σ > 0, ∃ ω > 0, ∀ t ≥ 0,
      paperEnergy ((solutionSemigroup P K).toStronglyContinuousSemigroup.realOperator t U₀) ≤
        σ * Real.exp (-ω * t) := by
  obtain ⟨M, hM_pos, ω, hω_pos, hdec⟩ := exists_uniform_paperEnergy_exponential_decay P K hγ hχ
  refine ⟨M * paperEnergy U₀ + 1, by positivity [paperEnergy_nonneg U₀], ω, hω_pos, fun t ht ↦ ?_⟩
  calc paperEnergy ((solutionSemigroup P K).toStronglyContinuousSemigroup.realOperator t U₀)
      ≤ M * paperEnergy U₀ * Real.exp (-ω * t) := hdec U₀ t ht
    _ ≤ (M * paperEnergy U₀ + 1) * Real.exp (-ω * t) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le

/-- **Theorem `\ref{TH3}` ($C_0$-semigroup formulation):** if $\gamma_g \neq 0$ and $\chi_g = 0$,
`solutionSemigroup P K` is uniformly exponentially stable on `EnergySpace P K`. -/
theorem solutionSemigroup_isUniformlyExponentiallyStable
    (hγ : gammaG P K ≠ 0) (hχ : chiG P K = 0) :
    (solutionSemigroup P K).toStronglyContinuousSemigroup.IsUniformlyExponentiallyStable :=
  (solutionSemigroup_isUniformlyExponentiallyStable_iff_energy_decay P K).mpr
    (exists_uniform_energy_exponential_decay P K hγ hχ)

/-- Concrete non-vacuity witness for **Theorem `\ref{TH3}`**: the porous thermoelastic semigroup on
`(stableMedium, expMemoryKernel)` satisfies $\gamma_g = 1 \neq 0$, $\chi_g = 0$, and is uniformly
exponentially stable on the non-degenerate Hilbert space `EnergySpace stableMedium expMemoryKernel`.
-/
theorem stableMedium_isUniformlyExponentiallyStable :
    (solutionSemigroup stableMedium expMemoryKernel).toStronglyContinuousSemigroup
      |>.IsUniformlyExponentiallyStable :=
  solutionSemigroup_isUniformlyExponentiallyStable stableMedium expMemoryKernel
    (by simp) (by simp)

/-- **Complete exponential stability dichotomy (Theorems `\ref{TH3}` and `\ref{TH4}`):** the
porous thermoelastic semigroup `solutionSemigroup P K` is uniformly exponentially stable on
`EnergySpace P K` if and only if $\gamma_g \neq 0$ and $\chi_g = 0$. -/
theorem solutionSemigroup_isUniformlyExponentiallyStable_iff :
    (solutionSemigroup P K).toStronglyContinuousSemigroup.IsUniformlyExponentiallyStable ↔
      gammaG P K ≠ 0 ∧ chiG P K = 0 := by
  constructor
  · intro hstab
    by_contra hneg
    have hor : gammaG P K = 0 ∨ (gammaG P K ≠ 0 ∧ chiG P K ≠ 0) := by
      by_cases hγ : gammaG P K = 0
      · exact Or.inl hγ
      · exact Or.inr ⟨hγ, fun hχ ↦ hneg ⟨hγ, hχ⟩⟩
    exact not_solutionSemigroup_isUniformlyExponentiallyStable P K hor hstab
  · rintro ⟨hγ, hχ⟩
    exact solutionSemigroup_isUniformlyExponentiallyStable P K hγ hχ

/-- Conditional dichotomy (`lines 421–423`): assuming $\gamma_g \neq 0$, `solutionSemigroup P K`
is uniformly exponentially stable if and only if $\chi_g = 0$. -/
theorem solutionSemigroup_isUniformlyExponentiallyStable_iff_chiG_eq_zero
    (hγ : gammaG P K ≠ 0) :
    (solutionSemigroup P K).toStronglyContinuousSemigroup.IsUniformlyExponentiallyStable ↔
      chiG P K = 0 := by
  rw [solutionSemigroup_isUniformlyExponentiallyStable_iff]
  simp [hγ]

/-- Complete `energy` decay dichotomy: uniform exponential decay of `energy` holds if and only if
$\gamma_g \neq 0$ and $\chi_g = 0$. -/
theorem exists_uniform_energy_exponential_decay_iff :
    (∃ M > 0, ∃ ω > 0, ∀ U₀ : EnergySpace P K, ∀ t ≥ 0,
      energy ((solutionSemigroup P K).toStronglyContinuousSemigroup.realOperator t U₀) ≤
        M * energy U₀ * Real.exp (-ω * t)) ↔
      gammaG P K ≠ 0 ∧ chiG P K = 0 :=
  (solutionSemigroup_isUniformlyExponentiallyStable_iff_energy_decay P K).symm.trans
    (solutionSemigroup_isUniformlyExponentiallyStable_iff P K)

/-- Complete `paperEnergy` decay dichotomy: uniform exponential decay of `paperEnergy` holds if and
only if $\gamma_g \neq 0$ and $\chi_g = 0$. -/
theorem exists_uniform_paperEnergy_exponential_decay_iff :
    (∃ M > 0, ∃ ω > 0, ∀ U₀ : EnergySpace P K, ∀ t ≥ 0,
      paperEnergy ((solutionSemigroup P K).toStronglyContinuousSemigroup.realOperator t U₀) ≤
        M * paperEnergy U₀ * Real.exp (-ω * t)) ↔
      gammaG P K ≠ 0 ∧ chiG P K = 0 :=
  (solutionSemigroup_isUniformlyExponentiallyStable_iff_paperEnergy_decay P K).symm.trans
    (solutionSemigroup_isUniformlyExponentiallyStable_iff P K)

end ExponentialStability

end Papers.arxiv_2307_04697

end
