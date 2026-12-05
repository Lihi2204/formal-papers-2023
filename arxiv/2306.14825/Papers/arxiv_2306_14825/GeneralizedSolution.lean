module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. M. Schütz, "Mesoscale mode coupling
   theory for the weakly asymmetric simple exclusion process", arXiv:2306.14825 (v1),
   https://arxiv.org/abs/2306.14825v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_14825.GaussianWitness

/-!
# Generalized Mesoscopic Solution Definition and Finite-ε Bridge

This module formalizes Definition 4.2 in Section 4.2 of Schütz (`arXiv:2306.14825v1`) under
standard Lean axioms:

- Generalized mesoscopic Laplace-domain DSF limit `mesoscopicSDiamondLap`
  and its agreement with `mesoscopicDSFLap` for $\chi \le \mathring{\chi}$.
- Power-ratio identities `\label{pzo2}` (`abs_p_sq_div_omega`, `abs_p_three_halves_div_omega`,
  `sq_abs_p_three_halves_div_omega`).
- The bracketed limit equation `\label{dMCTLFT4}` (`dMCTLFT4Bracket` and `IsGenMesosolFLT`), the
  exact finite-$\varepsilon$ rescaled variant retaining $-\mathring{\varphi}$
  (`dMCTLFT4BracketRescaled`, `IsGenMesosolFLTRescaled`), and the exact finite-$\varepsilon$
  bridge from `SatisfiesDMCTLFT` (`rpow_mul_sTildeEps_eq_inv_of_satisfiesDMCTLFT`).

## Main declarations

- `Papers.arxiv_2306_14825.mesoscopicSDiamondLap`,
  `Papers.arxiv_2306_14825.mesoscopicSDiamondLap_eq_mesoscopicDSFLap_of_le`,
  `Papers.arxiv_2306_14825.mesoscopicSDiamondLap_eq_chiRing_of_gt`
- `Papers.arxiv_2306_14825.abs_p_sq_div_omega`,
  `Papers.arxiv_2306_14825.abs_p_three_halves_div_omega`
- `Papers.arxiv_2306_14825.dMCTLFT4Bracket`,
  `Papers.arxiv_2306_14825.dMCTLFT4BracketRescaled`,
  `Papers.arxiv_2306_14825.three_add_two_mul_kappa_sub_two_theta_sub_phi_pos`,
  `Papers.arxiv_2306_14825.rpow_mul_sTildeEps_eq_inv_of_satisfiesDMCTLFT`
- `Papers.arxiv_2306_14825.IsGenMesosolFLT`,
  `Papers.arxiv_2306_14825.IsGenMesosolFLTRescaled`

## Source correspondence

Corresponds to `PSPDEX_Schuetz_arxiv.tex` (`arXiv:2306.14825v1`):
- `\label{Def:mesosolFLT}`, `\label{pzo2}`:
  `IsGenMesosolFLT`, `IsGenMesosolFLTRescaled`, `mesoscopicSDiamondLap`,
  `abs_p_sq_div_omega`, `abs_p_three_halves_div_omega`

## Formalization Notes

- In `\label{dMCTLFT4}`, the exponent $3 + 2\kappa - 2\mathring{\theta}$
  on $\varepsilon$ omits $-\mathring{\varphi}$ coming from `\label{dMCTLFT3}` when
  $\chi < \mathring{\chi}$; both exponents coincide for $\chi \ge \mathring{\chi}$
  (`phiRing_eq_zero_of_ge`) and remain positive for Theorem 1's parameters when
  $\chi < \mathring{\chi}$ (`three_add_two_mul_kappa_sub_two_theta_sub_phi_pos`).
-/

public section

noncomputable section

namespace Papers.arxiv_2306_14825

open MeasureTheory Real Filter
open scoped Topology

/-! ### Definition 4.2, power-ratio identities, and finite-ε MCT bridge -/

section GeneralizedSolutionDef

/-- Generalized mesoscopic Laplace-domain DSF limit
$\tilde{S}^\diamond(p, \omega) = \lim_{\varepsilon \to 0^+} \varepsilon^{\mathring{\theta}}
\tilde{S}(\varepsilon p, \varepsilon^\chi \omega)$. -/
def mesoscopicSDiamondLap (χ χ₁ χ₂ : ℝ) (S : ℝ → ℝ → ℝ → ℝ) (p ω : ℝ) : ℝ :=
  limUnder (𝓝[>] (0 : ℝ)) fun ε ↦
    ε ^ thetaRing χ χ₁ χ₂ * LaplaceTransform.realLaplaceTransform (S ε (ε * p)) (ε ^ χ * ω)

/-- Definitional expansion of `mesoscopicSDiamondLap`. -/
theorem mesoscopicSDiamondLap_def (χ χ₁ χ₂ : ℝ) (S : ℝ → ℝ → ℝ → ℝ) (p ω : ℝ) :
    mesoscopicSDiamondLap χ χ₁ χ₂ S p ω =
      limUnder (𝓝[>] (0 : ℝ)) fun ε ↦
        ε ^ thetaRing χ χ₁ χ₂ *
          LaplaceTransform.realLaplaceTransform (S ε (ε * p)) (ε ^ χ * ω) := by rfl

/-- When $\chi \le \mathring{\chi}$, `mesoscopicSDiamondLap` coincides with `mesoscopicDSFLap`. -/
theorem mesoscopicSDiamondLap_eq_mesoscopicDSFLap_of_le {χ χ₁ χ₂ : ℝ}
    {S : ℝ → ℝ → ℝ → ℝ} {p ω : ℝ} (hχ : χ ≤ chiRing χ₁ χ₂) :
    mesoscopicSDiamondLap χ χ₁ χ₂ S p ω = mesoscopicDSFLap χ S p ω := by
  rw [mesoscopicSDiamondLap_def, mesoscopicDSFLap_def, thetaRing_def,
    min_eq_left (by simpa [chiRing_def] using hχ)]

/-- When $\chi > \mathring{\chi}$, `mesoscopicSDiamondLap` rescales by
$\varepsilon^{\mathring{\chi}}$. -/
theorem mesoscopicSDiamondLap_eq_chiRing_of_gt {χ χ₁ χ₂ : ℝ}
    {S : ℝ → ℝ → ℝ → ℝ} {p ω : ℝ} (hχ : chiRing χ₁ χ₂ < χ) :
    mesoscopicSDiamondLap χ χ₁ χ₂ S p ω =
      limUnder (𝓝[>] (0 : ℝ)) fun ε ↦
        ε ^ chiRing χ₁ χ₂ * LaplaceTransform.realLaplaceTransform (S ε (ε * p)) (ε ^ χ * ω) := by
  rw [mesoscopicSDiamondLap_def, thetaRing_def, chiRing_def,
    min_eq_right (by simpa [chiRing_def] using hχ.le)]

/-- Power-ratio identity `\label{pzo2}` for $|p|^2 / \omega$. -/
theorem abs_p_sq_div_omega {z₁ z₂ l₁ l₂ p ω : ℝ}
    (hl₁ : 0 < l₁) (hl₂ : 0 < l₂) (hp : p ≠ 0) (hω : 0 < ω) (hz12 : z₂ - z₁ ≠ 0) :
    |p| ^ (2 : ℝ) / ω =
      (scalVarTildeU l₁ z₁ p ω / l₁) ^ ((z₂ - 2) / (z₂ - z₁)) *
        (scalVarTildeU l₂ z₂ p ω / l₂) ^ ((2 - z₁) / (z₂ - z₁)) :=
  abs_p_rpow_div_omega hl₁ hl₂ hp hω hz12

/-- Power-ratio identity `\label{pzo2}` for $|p|^{3/2} / \omega$. -/
theorem abs_p_three_halves_div_omega {z₁ z₂ l₁ l₂ p ω : ℝ}
    (hl₁ : 0 < l₁) (hl₂ : 0 < l₂) (hp : p ≠ 0) (hω : 0 < ω) (hz12 : z₂ - z₁ ≠ 0) :
    |p| ^ (3 / 2 : ℝ) / ω =
      (scalVarTildeU l₁ z₁ p ω / l₁) ^ ((z₂ - 3 / 2) / (z₂ - z₁)) *
        (scalVarTildeU l₂ z₂ p ω / l₂) ^ ((3 / 2 - z₁) / (z₂ - z₁)) :=
  abs_p_rpow_div_omega hl₁ hl₂ hp hω hz12

/-- Identity $(|p|^{3/2} / \omega)^2 = |p|^3 / \omega^2$ linking `\label{pzo2}` to
`\label{dMCTLFT4}`. -/
theorem sq_abs_p_three_halves_div_omega (p ω : ℝ) :
    (|p| ^ (3 / 2 : ℝ) / ω) ^ 2 = |p| ^ (3 : ℝ) / ω ^ 2 := by
  rw [div_pow, ← Real.rpow_natCast (|p| ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul (abs_nonneg p)]
  norm_num

/-- Bracketed expression inside the limit of `\label{dMCTLFT4}`. -/
def dMCTLFT4Bracket (D g κ χ χ₁ χ₂ z₁ z₂ l₁ l₂ : ℝ) (s : ℝ → ℝ → ℝ) (p ω ε : ℝ) : ℝ :=
  ε ^ (χ - thetaRing χ χ₁ χ₂) +
    (lapEigenval (ε * |p|) / (ε ^ 2 * |p| ^ 2)) *
      (ε ^ (2 - thetaRing χ χ₁ χ₂) * (|p| ^ 2 / ω) * D +
        2 * g ^ 2 * ε ^ (3 + 2 * κ - 2 * thetaRing χ χ₁ χ₂) * (|p| ^ 3 / ω ^ 2) *
          mTildeDiamond χ χ₁ χ₂ z₁ z₂ s
            (scalVarTildeU l₁ z₁ p ω) (scalVarTildeU l₂ z₂ p ω))

/-- Definitional expansion of `dMCTLFT4Bracket`. -/
theorem dMCTLFT4Bracket_def (D g κ χ χ₁ χ₂ z₁ z₂ l₁ l₂ : ℝ) (s : ℝ → ℝ → ℝ) (p ω ε : ℝ) :
    dMCTLFT4Bracket D g κ χ χ₁ χ₂ z₁ z₂ l₁ l₂ s p ω ε =
      ε ^ (χ - thetaRing χ χ₁ χ₂) +
        (lapEigenval (ε * |p|) / (ε ^ 2 * |p| ^ 2)) *
          (ε ^ (2 - thetaRing χ χ₁ χ₂) * (|p| ^ 2 / ω) * D +
            2 * g ^ 2 * ε ^ (3 + 2 * κ - 2 * thetaRing χ χ₁ χ₂) * (|p| ^ 3 / ω ^ 2) *
              mTildeDiamond χ χ₁ χ₂ z₁ z₂ s
                (scalVarTildeU l₁ z₁ p ω) (scalVarTildeU l₂ z₂ p ω)) := by rfl

/-- Exact rescaled bracket from `\label{dMCTLFT3}`, retaining $-\mathring{\varphi}$ in the
$\varepsilon$-exponent of the memory term. -/
def dMCTLFT4BracketRescaled (D g κ χ χ₁ χ₂ z₁ z₂ l₁ l₂ : ℝ) (s : ℝ → ℝ → ℝ)
    (p ω ε : ℝ) : ℝ :=
  ε ^ (χ - thetaRing χ χ₁ χ₂) +
    (lapEigenval (ε * |p|) / (ε ^ 2 * |p| ^ 2)) *
      (ε ^ (2 - thetaRing χ χ₁ χ₂) * (|p| ^ 2 / ω) * D +
        2 * g ^ 2 *
          ε ^ (3 + 2 * κ - 2 * thetaRing χ χ₁ χ₂ - phiRing χ χ₁ χ₂ z₁ z₂) *
          (|p| ^ 3 / ω ^ 2) *
          mTildeDiamond χ χ₁ χ₂ z₁ z₂ s
            (scalVarTildeU l₁ z₁ p ω) (scalVarTildeU l₂ z₂ p ω))

/-- Definitional expansion of `dMCTLFT4BracketRescaled`. -/
theorem dMCTLFT4BracketRescaled_def (D g κ χ χ₁ χ₂ z₁ z₂ l₁ l₂ : ℝ) (s : ℝ → ℝ → ℝ)
    (p ω ε : ℝ) :
    dMCTLFT4BracketRescaled D g κ χ χ₁ χ₂ z₁ z₂ l₁ l₂ s p ω ε =
      ε ^ (χ - thetaRing χ χ₁ χ₂) +
        (lapEigenval (ε * |p|) / (ε ^ 2 * |p| ^ 2)) *
          (ε ^ (2 - thetaRing χ χ₁ χ₂) * (|p| ^ 2 / ω) * D +
            2 * g ^ 2 *
              ε ^ (3 + 2 * κ - 2 * thetaRing χ χ₁ χ₂ - phiRing χ χ₁ χ₂ z₁ z₂) *
              (|p| ^ 3 / ω ^ 2) *
              mTildeDiamond χ χ₁ χ₂ z₁ z₂ s
                (scalVarTildeU l₁ z₁ p ω) (scalVarTildeU l₂ z₂ p ω)) := by rfl

/-- Printed `\label{dMCTLFT4}` and exact rescaled `\label{dMCTLFT3}` brackets coincide whenever
$\chi \ge \mathring{\chi}$. -/
theorem dMCTLFT4Bracket_eq_rescaled_of_ge {D g κ χ χ₁ χ₂ z₁ z₂ l₁ l₂ : ℝ}
    {s : ℝ → ℝ → ℝ} {p ω ε : ℝ} (hz₁ : 0 < z₁) (hz₂ : 0 < z₂) (hχ : chiRing χ₁ χ₂ ≤ χ) :
    dMCTLFT4Bracket D g κ χ χ₁ χ₂ z₁ z₂ l₁ l₂ s p ω ε =
      dMCTLFT4BracketRescaled D g κ χ χ₁ χ₂ z₁ z₂ l₁ l₂ s p ω ε := by
  rw [dMCTLFT4Bracket_def, dMCTLFT4BracketRescaled_def,
    phiRing_eq_zero_of_ge hz₁ hz₂ hχ, sub_zero]

/-- Positivity of the rescaled memory $\varepsilon$-exponent $3 + 2\kappa - 2\mathring{\theta} -
\mathring{\varphi}$ for Theorem 1's parameters when $\chi < \mathring{\chi}$. -/
theorem three_add_two_mul_kappa_sub_two_theta_sub_phi_pos {κ χ : ℝ}
    (hχ : χ < chiRing (3 / 2 + κ) 2) :
    0 < 3 + 2 * κ - 2 * thetaRing χ (3 / 2 + κ) 2 - phiRing χ (3 / 2 + κ) 2 (3 / 2) 2 := by
  rw [phiRing_def, thetaRing_def, chiRing_def] at *
  have hθ : min χ (min (3 / 2 + κ) 2) = χ := min_eq_left hχ.le
  rw [hθ]
  have h1 : χ < 3 / 2 + κ := lt_of_lt_of_le hχ (min_le_left _ _)
  have hphi_le : min ((3 / 2 + κ - χ) / (3 / 2)) ((2 - χ) / 2) ≤ (3 / 2 + κ - χ) / (3 / 2) :=
    min_le_left _ _
  linarith [h1, hphi_le]

/-- Exact finite-$\varepsilon$ equivalence bridging `SatisfiesDMCTLFT` to the
rescaled limit variables $\varepsilon^{\mathring{\theta} - \chi} \tilde{s}_\varepsilon$ and
$\varepsilon^{\mathring{\theta} - \chi + \mathring{\varphi}} \tilde{m}_\varepsilon$. -/
theorem rpow_mul_sTildeEps_eq_inv_of_satisfiesDMCTLFT {D b ρ κ χ χ₁ χ₂ z₁ z₂ l₁ l₂ ε p ω : ℝ}
    {S sε : ℝ → ℝ → ℝ → ℝ}
    (hε : 0 < ε) (hω : 0 < ω) (hl₁ : 0 < l₁) (hl₂ : 0 < l₂) (hp : 0 < p)
    (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) (hz12 : z₂ - z₁ ≠ 0)
    (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1)
    (hsym : ∀ x y, sε ε (-x) (-y) = sε ε x y)
    (hscale : ∀ q t, 0 < t →
      S ε q t = (compressibility ρ / Real.sqrt (2 * Real.pi)) *
        sε ε (ε ^ ((χ₁ - χ) / z₁) * scalVarU l₁ z₁ (q / ε) (ε ^ χ * t))
          (ε ^ ((χ₂ - χ) / z₂) * scalVarU l₂ z₂ (q / ε) (ε ^ χ * t))) :
    let θ := thetaRing χ χ₁ χ₂
    let φ := phiRing χ χ₁ χ₂ z₁ z₂
    let u₁ := scalVarTildeU l₁ z₁ p ω
    let u₂ := scalVarTildeU l₂ z₂ p ω
    let denom := ε ^ (χ - θ) +
      (lapEigenval (ε * |p|) / (ε ^ 2 * |p| ^ 2)) *
        (ε ^ (2 - θ) * (|p| ^ 2 / ω) * D +
          2 * effCoupling b ρ ^ 2 * ε ^ (3 + 2 * κ - 2 * θ - φ) * (|p| ^ 3 / ω ^ 2) *
            (ε ^ (θ - χ + φ) * mTildeEps ε χ χ₁ χ₂ z₁ z₂ l₁ l₂ sε u₁ u₂))
    SatisfiesDMCTLFT (compressibility ρ) D (couplingStrength (b * ε ^ κ)) (S ε)
        (ε * p) (ε ^ χ * ω) ↔
      denom ≠ 0 ∧ ε ^ (θ - χ) * sTildeEps ε χ χ₁ χ₂ z₁ z₂ sε u₁ u₂ = denom⁻¹ := by
  dsimp only
  set θ := thetaRing χ χ₁ χ₂
  set φ := phiRing χ χ₁ χ₂ z₁ z₂
  set g := effCoupling b ρ
  set u₁ := scalVarTildeU l₁ z₁ p ω
  set u₂ := scalVarTildeU l₂ z₂ p ω
  set sT := sTildeEps ε χ χ₁ χ₂ z₁ z₂ sε u₁ u₂
  set mT := mTildeEps ε χ χ₁ χ₂ z₁ z₂ l₁ l₂ sε u₁ u₂
  set e := lapEigenval (ε * |p|) / (ε ^ 2 * |p| ^ 2)
  set denom₀ := 1 + e * (ε ^ (2 - χ) * (|p| ^ 2 / ω) * D +
    2 * g ^ 2 * ε ^ (3 + 2 * κ - 2 * χ) * (|p| ^ 3 / ω ^ 2) * mT)
  set denom := ε ^ (χ - θ) + e * (ε ^ (2 - θ) * (|p| ^ 2 / ω) * D +
    2 * g ^ 2 * ε ^ (3 + 2 * κ - 2 * θ - φ) * (|p| ^ 3 / ω ^ 2) * (ε ^ (θ - χ + φ) * mT))
  have hiff := satisfiesDMCTLFT_iff_scaled (D := D) (b := b) (κ := κ)
    hε hω hl₁ hl₂ hp hz₁ hz₂ hz12 hρ₀ hρ₁ hsym hscale
  change SatisfiesDMCTLFT (compressibility ρ) D (couplingStrength (b * ε ^ κ)) (S ε)
      (ε * p) (ε ^ χ * ω) ↔ denom₀ ≠ 0 ∧ sT = denom₀⁻¹ at hiff
  have hpow_ne : ε ^ (χ - θ) ≠ 0 := (Real.rpow_pos_of_pos hε _).ne'
  have hpow_inv : (ε ^ (χ - θ))⁻¹ = ε ^ (θ - χ) := by
    rw [← Real.rpow_neg hε.le]
    congr 1
    ring
  have hdenom_eq : denom = ε ^ (χ - θ) * denom₀ := by
    dsimp [denom, denom₀]
    have h1 : ε ^ (2 - θ) = ε ^ (χ - θ) * ε ^ (2 - χ) := by
      rw [← Real.rpow_add hε]
      congr 1
      ring
    have h2 : ε ^ (3 + 2 * κ - 2 * θ - φ) * ε ^ (θ - χ + φ) =
        ε ^ (χ - θ) * ε ^ (3 + 2 * κ - 2 * χ) := by
      rw [← Real.rpow_add hε, ← Real.rpow_add hε]
      congr 1
      ring
    calc ε ^ (χ - θ) + e * (ε ^ (2 - θ) * (|p| ^ 2 / ω) * D +
          2 * g ^ 2 * ε ^ (3 + 2 * κ - 2 * θ - φ) * (|p| ^ 3 / ω ^ 2) *
            (ε ^ (θ - χ + φ) * mT))
        = ε ^ (χ - θ) + e * (ε ^ (2 - θ) * (|p| ^ 2 / ω) * D +
            2 * g ^ 2 * (ε ^ (3 + 2 * κ - 2 * θ - φ) * ε ^ (θ - χ + φ)) *
              (|p| ^ 3 / ω ^ 2) * mT) := by ring
      _ = ε ^ (χ - θ) + e * ((ε ^ (χ - θ) * ε ^ (2 - χ)) * (|p| ^ 2 / ω) * D +
            2 * g ^ 2 * (ε ^ (χ - θ) * ε ^ (3 + 2 * κ - 2 * χ)) *
              (|p| ^ 3 / ω ^ 2) * mT) := by rw [h1, h2]
      _ = ε ^ (χ - θ) * (1 + e * (ε ^ (2 - χ) * (|p| ^ 2 / ω) * D +
            2 * g ^ 2 * ε ^ (3 + 2 * κ - 2 * χ) * (|p| ^ 3 / ω ^ 2) * mT)) := by ring
  rw [hiff, hdenom_eq]
  constructor
  · rintro ⟨hd0, hs0⟩
    refine ⟨mul_ne_zero hpow_ne hd0, ?_⟩
    rw [hs0, mul_inv_rev, hpow_inv, mul_comm]
  · rintro ⟨hd, hs⟩
    have hd0 : denom₀ ≠ 0 := right_ne_zero_of_mul hd
    refine ⟨hd0, ?_⟩
    rw [mul_inv_rev, hpow_inv, mul_comm denom₀⁻¹ (ε ^ (θ - χ))] at hs
    exact mul_left_cancel₀ (Real.rpow_pos_of_pos hε (θ - χ)).ne' hs

/-- Definition 4.2: $(p, \omega)$ gives a generalized mesoscopic
solution of `\label{dMCTLFT}` at parameters $(z_1, z_2, l_1, l_2, \chi_1, \chi_2)$ if the
bracket in `\label{dMCTLFT4}` is eventually nonzero and its reciprocal converges to
$\tilde{s}^\diamond(\tilde{u}_1, \tilde{u}_2)$ as $\varepsilon \to 0^+$. -/
def IsGenMesosolFLT (D g κ χ χ₁ χ₂ z₁ z₂ l₁ l₂ : ℝ) (s : ℝ → ℝ → ℝ) (p ω : ℝ) : Prop :=
  let u₁ := scalVarTildeU l₁ z₁ p ω
  let u₂ := scalVarTildeU l₂ z₂ p ω
  (∀ᶠ ε in 𝓝[>] (0 : ℝ), dMCTLFT4Bracket D g κ χ χ₁ χ₂ z₁ z₂ l₁ l₂ s p ω ε ≠ 0) ∧
    Tendsto (fun ε ↦ (dMCTLFT4Bracket D g κ χ χ₁ χ₂ z₁ z₂ l₁ l₂ s p ω ε)⁻¹)
      (𝓝[>] (0 : ℝ)) (𝓝 (sTildeDiamond χ χ₁ χ₂ z₁ z₂ s u₁ u₂))

/-- Definitional expansion of `IsGenMesosolFLT`. -/
theorem isGenMesosolFLT_def (D g κ χ χ₁ χ₂ z₁ z₂ l₁ l₂ : ℝ) (s : ℝ → ℝ → ℝ) (p ω : ℝ) :
    IsGenMesosolFLT D g κ χ χ₁ χ₂ z₁ z₂ l₁ l₂ s p ω =
      ((∀ᶠ ε in 𝓝[>] (0 : ℝ), dMCTLFT4Bracket D g κ χ χ₁ χ₂ z₁ z₂ l₁ l₂ s p ω ε ≠ 0) ∧
        Tendsto (fun ε ↦ (dMCTLFT4Bracket D g κ χ χ₁ χ₂ z₁ z₂ l₁ l₂ s p ω ε)⁻¹)
          (𝓝[>] (0 : ℝ))
          (𝓝 (sTildeDiamond χ χ₁ χ₂ z₁ z₂ s
            (scalVarTildeU l₁ z₁ p ω) (scalVarTildeU l₂ z₂ p ω)))) := by rfl

/-- Exact rescaled variant of Definition 4.2 retaining $-\mathring{\varphi}$ from
`\label{dMCTLFT3}`. -/
def IsGenMesosolFLTRescaled (D g κ χ χ₁ χ₂ z₁ z₂ l₁ l₂ : ℝ) (s : ℝ → ℝ → ℝ)
    (p ω : ℝ) : Prop :=
  let u₁ := scalVarTildeU l₁ z₁ p ω
  let u₂ := scalVarTildeU l₂ z₂ p ω
  (∀ᶠ ε in 𝓝[>] (0 : ℝ), dMCTLFT4BracketRescaled D g κ χ χ₁ χ₂ z₁ z₂ l₁ l₂ s p ω ε ≠ 0) ∧
    Tendsto (fun ε ↦ (dMCTLFT4BracketRescaled D g κ χ χ₁ χ₂ z₁ z₂ l₁ l₂ s p ω ε)⁻¹)
      (𝓝[>] (0 : ℝ)) (𝓝 (sTildeDiamond χ χ₁ χ₂ z₁ z₂ s u₁ u₂))

/-- Definitional expansion of `IsGenMesosolFLTRescaled`. -/
theorem isGenMesosolFLTRescaled_def (D g κ χ χ₁ χ₂ z₁ z₂ l₁ l₂ : ℝ) (s : ℝ → ℝ → ℝ)
    (p ω : ℝ) :
    IsGenMesosolFLTRescaled D g κ χ χ₁ χ₂ z₁ z₂ l₁ l₂ s p ω =
      ((∀ᶠ ε in 𝓝[>] (0 : ℝ),
          dMCTLFT4BracketRescaled D g κ χ χ₁ χ₂ z₁ z₂ l₁ l₂ s p ω ε ≠ 0) ∧
        Tendsto (fun ε ↦ (dMCTLFT4BracketRescaled D g κ χ χ₁ χ₂ z₁ z₂ l₁ l₂ s p ω ε)⁻¹)
          (𝓝[>] (0 : ℝ))
          (𝓝 (sTildeDiamond χ χ₁ χ₂ z₁ z₂ s
            (scalVarTildeU l₁ z₁ p ω) (scalVarTildeU l₂ z₂ p ω)))) := by rfl

/-- `IsGenMesosolFLT` and `IsGenMesosolFLTRescaled` agree whenever $\chi \ge \mathring{\chi}$. -/
theorem isGenMesosolFLT_iff_rescaled_of_ge {D g κ χ χ₁ χ₂ z₁ z₂ l₁ l₂ : ℝ}
    {s : ℝ → ℝ → ℝ} {p ω : ℝ} (hz₁ : 0 < z₁) (hz₂ : 0 < z₂) (hχ : chiRing χ₁ χ₂ ≤ χ) :
    IsGenMesosolFLT D g κ χ χ₁ χ₂ z₁ z₂ l₁ l₂ s p ω ↔
      IsGenMesosolFLTRescaled D g κ χ χ₁ χ₂ z₁ z₂ l₁ l₂ s p ω := by
  simp only [IsGenMesosolFLT, IsGenMesosolFLTRescaled,
    dMCTLFT4Bracket_eq_rescaled_of_ge hz₁ hz₂ hχ]

end GeneralizedSolutionDef

end Papers.arxiv_2306_14825

end

end
