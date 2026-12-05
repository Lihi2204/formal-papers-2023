module

public import PaperLib.Analysis.SpecialFunctions.GammaNeuman
public import PaperLib.Probability.Distributions.GammaMomentMatching
public import Papers.arxiv_2309_08423.AppendixDerivation
public import Papers.arxiv_2309_08423.CorrelatedChannel
public import TauCeti.Probability.Distributions.Gamma.Cdf

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José~David~Vega-Sánchez,
   Luis~Urquiza-Aguiar, Martha Cecilia Paredes Paredes, Diana~Pamela~Moya~Osorio, "A Simple
   Method for the Performance Analysis of Fluid Antenna Systems under Correlated Nakagami-$m$
   Fading", arXiv:2309.08423 (v1), https://arxiv.org/abs/2309.08423. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2309.08423/README.md.
-/

/-!
# Asymptotic Matching, Propositions 1 & 2, Diversity Order, and Section IV Analysis

This module formalizes:
1. Appendix A Equation (12) (`\label{Apeq4}`): the Gamma distribution approximation CDF
   $\widetilde{F}_{g_{\mathrm{FAS}}}(x) = \frac{\Upsilon(\alpha, x / \beta)}{\Gamma(\alpha)}$
   (`gammaApproxCDF`), its identification with `ProbabilityTheory.gammaMeasure` and
   `ProbabilityTheory.gammaScaleMeasure`, its small-$x$ asymptotic
   $\widetilde{a}_0 x^\alpha$ (`gammaAsymptoticCDF`), and the unique solution of the asymptotic
   matching system $\widetilde{b}_0 = b_0, \widetilde{a}_0 = a_0$ (`asymptoticMatching_iff`).
2. Section III Proposition 1 (`\label{Propos1}`, Equations (6), (7a), (7b)) and Remark 1
   (`\label{remark1}`): the closed-form outage probability approximation (`outageProbApprox`), its
   canonical `gammaScaleMeasure` representation, asymptotic equivalence to Equations (10) and (4),
   exact $N = 1$ reduction, and validity under Jake's spatial correlation model (`μ^2 < 1`).
3. Section III Proposition 2 (`\label{Propos2}`, Equation (8)) and Remark 2 (`\label{remark2}`):
   the high-SNR asymptotic outage probability (`asymptoticOutageProb`), global non-asymptotic
   sandwich bounds, and diversity order $G_d = N m$ (`diversityOrder`).
4. Section IV properties: strict monotonicity in threshold $\gamma_{\mathrm{th}}$ and antitone
   decay in average SNR $\overline{\gamma}$, the $N$-port unfaded AWGN limit
   (`tendsto_exactOutageProb_atTop_fading_eq_awgnOutageProb`), the normalized mean-square error
   (`nmse`) goodness-of-fit metric (Table I) with a counterexample to the literal unsquared
   denominator printed on line 417 (`nmseLiteralL417_ne_nmse`), and Figure 1 correlated
   intended-domain joint non-vacuity checks (`W = 0.3`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Nat Topology

namespace Papers.arxiv_2309_08423

/-! ### Appendix A Equation (12): Gamma Approximation CDF and Asymptotic Matching -/

/-- **Appendix A Equation (12) (`\label{Apeq4}`)**:
Gamma distribution cumulative distribution function
$\widetilde{F}_{g_{\mathrm{FAS}}}(x) = \frac{\Upsilon(\alpha, x / \beta)}{\Gamma(\alpha)}$ with
shape parameter $\alpha$ and scale parameter $\beta$. -/
def gammaApproxCDF (α β x : ℝ) : ℝ :=
  TauCeti.lowerIncompleteGamma α (x / β) / Real.Gamma α

theorem gammaApproxCDF_def (α β x : ℝ) :
    gammaApproxCDF α β x = TauCeti.lowerIncompleteGamma α (x / β) / Real.Gamma α := by
  unfold gammaApproxCDF
  rfl

/-- Identification of `gammaApproxCDF` with `TauCeti.regularizedGamma`. -/
theorem gammaApproxCDF_eq_regularizedGamma (α β x : ℝ) :
    gammaApproxCDF α β x = TauCeti.regularizedGamma α (x / β) := by
  rw [gammaApproxCDF, TauCeti.regularizedGamma_eq_div]

/-- Identification of `gammaApproxCDF` with the canonical `Mathlib`/`TauCeti` Gamma distribution
cumulative distribution function `cdf (gammaMeasure α β⁻¹) x`. -/
theorem gammaApproxCDF_eq_cdf_gammaMeasure {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (x : ℝ) :
    gammaApproxCDF α β x = cdf (gammaMeasure α β⁻¹) x := by
  rw [gammaApproxCDF_eq_regularizedGamma,
    TauCeti.Probability.cdf_gammaMeasure_eq hα (inv_pos.mpr hβ), inv_mul_eq_div]

/-- Identification of `gammaApproxCDF` with the canonical scale-parameterized Gamma measure
cumulative distribution function `cdf (gammaScaleMeasure α β) x`
(`PaperLib.Probability.Distributions.GammaMomentMatching`). -/
theorem gammaApproxCDF_eq_cdf_gammaScaleMeasure {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (x : ℝ) :
    gammaApproxCDF α β x = cdf (gammaScaleMeasure α β) x := by
  rw [gammaApproxCDF_eq_regularizedGamma, cdf_gammaScaleMeasure_eq hα hβ]

/-- Leading small-$x$ asymptotic coefficient
$\widetilde{a}_0 = \frac{1}{\beta^\alpha \alpha \Gamma(\alpha)}$ of the Gamma approximation CDF in
Appendix A Equation (12) (`\label{Apeq4}`). -/
def gammaAsymptoticCoeff (α β : ℝ) : ℝ :=
  1 / (β ^ α * α * Real.Gamma α)

theorem gammaAsymptoticCoeff_def (α β : ℝ) :
    gammaAsymptoticCoeff α β = 1 / (β ^ α * α * Real.Gamma α) := by
  unfold gammaAsymptoticCoeff
  rfl

theorem gammaAsymptoticCoeff_pos {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    0 < gammaAsymptoticCoeff α β := by
  unfold gammaAsymptoticCoeff
  have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
  have hpow : 0 < β ^ α := Real.rpow_pos_of_pos hβ α
  positivity

/-- Leading small-$x$ asymptotic exponent $\widetilde{b}_0 = \alpha$ of the Gamma approximation CDF
in Appendix A Equation (12) (`\label{Apeq4}`). -/
def gammaAsymptoticExponent (α : ℝ) : ℝ :=
  α

@[simp]
theorem gammaAsymptoticExponent_def (α : ℝ) :
    gammaAsymptoticExponent α = α := by
  unfold gammaAsymptoticExponent
  rfl

/-- **Appendix A Equation (12) (`\label{Apeq4}`, right)**:
Asymptotic power-law form
$\widetilde{F}_{g_{\mathrm{FAS}}}^{\mathrm{asymp}}(x) = \widetilde{a}_0 x^\alpha =
\frac{1}{\beta^\alpha \alpha \Gamma(\alpha)} x^\alpha$ of the Gamma approximation CDF as
$x \to 0^+$. -/
def gammaAsymptoticCDF (α β x : ℝ) : ℝ :=
  gammaAsymptoticCoeff α β * x ^ α

theorem gammaAsymptoticCDF_def (α β x : ℝ) :
    gammaAsymptoticCDF α β x = gammaAsymptoticCoeff α β * x ^ α := by
  unfold gammaAsymptoticCDF
  rfl

/-- Small-$x$ asymptotic equivalence in Appendix A Equation (12):
$$\lim_{x \to 0^+} \frac{\widetilde{F}_{g_{\mathrm{FAS}}}(x)}{\widetilde{a}_0 x^\alpha} = 1.$$ -/
theorem tendsto_gammaApproxCDF_div_gammaAsymptoticCDF {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    Tendsto (fun x : ℝ ↦ gammaApproxCDF α β x / gammaAsymptoticCDF α β x)
      (𝓝[>] 0) (𝓝 1) := by
  have hscale : Tendsto (fun x : ℝ ↦ x / β) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hcont : Continuous fun x : ℝ ↦ x / β := by fun_prop
      simpa using (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
      exact div_pos hx hβ
  have hlim := (Real.tendsto_lowerIncompleteGamma_div_rpow_nhdsGT_zero hα).comp hscale
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  dsimp [Function.comp_apply]
  unfold gammaApproxCDF gammaAsymptoticCDF gammaAsymptoticCoeff
  rw [Real.div_rpow hx.le hβ.le]
  have hG_ne : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα).ne'
  have hβ_ne : β ^ α ≠ 0 := (Real.rpow_pos_of_pos hβ α).ne'
  have hx_ne : x ^ α ≠ 0 := (Real.rpow_pos_of_pos hx α).ne'
  have hα_ne : α ≠ 0 := hα.ne'
  field_simp

/-- **Asymptotic Matching Characterization (Appendix A, line 454, `\cite{Perim}`)**:
For $\alpha > 0$, $\beta > 0$, $a_0 > 0$, and $b_0 > 0$, the asymptotic matching equations
$\widetilde{b}_0(\alpha) = b_0$ and $\widetilde{a}_0(\alpha, \beta) = a_0$ hold if and only if
$\alpha = b_0$ and $\beta = \left(\frac{1}{\Gamma(\alpha)\, a_0\, \alpha}\right)^{1 / \alpha}$. -/
theorem asymptoticMatching_iff {α β a₀ b₀ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (ha₀ : 0 < a₀) :
    (gammaAsymptoticExponent α = b₀ ∧ gammaAsymptoticCoeff α β = a₀) ↔
      (α = b₀ ∧ β = (1 / (Real.Gamma α * a₀ * α)) ^ (1 / α)) := by
  refine and_congr_right fun _ ↦ ?_
  unfold gammaAsymptoticCoeff
  have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
  have hβpow : 0 < β ^ α := Real.rpow_pos_of_pos hβ α
  constructor
  · intro h
    have h1 : β ^ α = 1 / (Real.Gamma α * a₀ * α) := by
      have hG_ne : Real.Gamma α ≠ 0 := hG.ne'
      have ha₀_ne : a₀ ≠ 0 := ha₀.ne'
      have hα_ne : α ≠ 0 := hα.ne'
      have hβ_ne : β ^ α ≠ 0 := hβpow.ne'
      have hmul : 1 = a₀ * (β ^ α * α * Real.Gamma α) :=
        (div_eq_iff (by positivity)).mp h
      rw [eq_div_iff (by positivity)]
      linarith
    have h2 := congrArg (fun u : ℝ ↦ u ^ (1 / α)) h1
    rw [← Real.rpow_mul hβ.le, mul_one_div_cancel hα.ne', Real.rpow_one] at h2
    exact h2
  · intro h
    have hpos_rhs : 0 < 1 / (Real.Gamma α * a₀ * α) := by positivity
    have h1 : β ^ α = 1 / (Real.Gamma α * a₀ * α) := by
      rw [h, ← Real.rpow_mul hpos_rhs.le, one_div_mul_cancel hα.ne', Real.rpow_one]
    rw [h1]
    have hG_ne : Real.Gamma α ≠ 0 := hG.ne'
    have ha₀_ne : a₀ ≠ 0 := ha₀.ne'
    have hα_ne : α ≠ 0 := hα.ne'
    field_simp

/-! ### Section III Proposition 1: Outage Probability Approximation (Equations 6, 7a, 7b) -/

/-- **Equation (7a, left) (`\label{eq7a}`)**:
Gamma shape parameter $\alpha = m N$ obtained by asymptotic matching. -/
def gammaShapeAlpha (N : ℕ) (m : ℝ) : ℝ :=
  m * (N : ℝ)

@[simp]
theorem gammaShapeAlpha_def (N : ℕ) (m : ℝ) :
    gammaShapeAlpha N m = m * (N : ℝ) := by
  unfold gammaShapeAlpha
  rfl

theorem gammaShapeAlpha_eq_asymptoticExponentB0 (N : ℕ) (m : ℝ) :
    gammaShapeAlpha N m = asymptoticExponentB0 N m := by
  rw [gammaShapeAlpha_def, asymptoticExponentB0_def]

theorem gammaShapeAlpha_pos {N : ℕ} {m : ℝ} (hN : 1 ≤ N) (hm : 0 < m) :
    0 < gammaShapeAlpha N m := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  exact mul_pos hm hN_pos

/-- **Equation (7a, right) (`\label{eq7a}`)**:
Gamma scale parameter
$$\beta = \left(\frac{1}{\Gamma(\alpha)\, a_0\, \alpha}\right)^{1 / \alpha}$$
obtained by asymptotic matching. -/
def gammaScaleBeta (N : ℕ) (m : ℝ) (Ω μ : ℕ → ℝ) : ℝ :=
  (1 / (Real.Gamma (gammaShapeAlpha N m) * asymptoticCoeffA0 N m Ω μ * gammaShapeAlpha N m)) ^
    (1 / gammaShapeAlpha N m)

theorem gammaScaleBeta_def (N : ℕ) (m : ℝ) (Ω μ : ℕ → ℝ) :
    gammaScaleBeta N m Ω μ =
      (1 / (Real.Gamma (gammaShapeAlpha N m) * asymptoticCoeffA0 N m Ω μ * gammaShapeAlpha N m)) ^
        (1 / gammaShapeAlpha N m) := by
  unfold gammaScaleBeta
  rfl

theorem gammaScaleBeta_pos {N : ℕ} {m : ℝ} {Ω μ : ℕ → ℝ}
    (hN : 1 ≤ N) (hm : 0 < m) (hΩ₁ : 0 < Ω 1)
    (hΩ : ∀ k ∈ Finset.Icc 2 N, 0 < Ω k)
    (hμ : ∀ k ∈ Finset.Icc 2 N, (μ k) ^ 2 < 1) :
    0 < gammaScaleBeta N m Ω μ := by
  unfold gammaScaleBeta
  have hα : 0 < gammaShapeAlpha N m := gammaShapeAlpha_pos hN hm
  have hG : 0 < Real.Gamma (gammaShapeAlpha N m) := Real.Gamma_pos_of_pos hα
  have ha₀ : 0 < asymptoticCoeffA0 N m Ω μ := asymptoticCoeffA0_pos hm hΩ₁ hΩ hμ
  exact Real.rpow_pos_of_pos (by positivity) _

/-- Fundamental power identity $\beta^\alpha = \frac{1}{\Gamma(\alpha)\, a_0\, \alpha}$ for the
asymptotic matching parameters of Equation (7a). -/
theorem gammaScaleBeta_rpow_alpha {N : ℕ} {m : ℝ} {Ω μ : ℕ → ℝ}
    (hN : 1 ≤ N) (hm : 0 < m) (hΩ₁ : 0 < Ω 1)
    (hΩ : ∀ k ∈ Finset.Icc 2 N, 0 < Ω k)
    (hμ : ∀ k ∈ Finset.Icc 2 N, (μ k) ^ 2 < 1) :
    gammaScaleBeta N m Ω μ ^ gammaShapeAlpha N m =
      1 / (Real.Gamma (gammaShapeAlpha N m) *
        asymptoticCoeffA0 N m Ω μ * gammaShapeAlpha N m) := by
  unfold gammaScaleBeta
  have hα : 0 < gammaShapeAlpha N m := gammaShapeAlpha_pos hN hm
  have hG : 0 < Real.Gamma (gammaShapeAlpha N m) := Real.Gamma_pos_of_pos hα
  have ha₀ : 0 < asymptoticCoeffA0 N m Ω μ := asymptoticCoeffA0_pos hm hΩ₁ hΩ hμ
  have hbase :
      0 < 1 / (Real.Gamma (gammaShapeAlpha N m) *
        asymptoticCoeffA0 N m Ω μ * gammaShapeAlpha N m) := by positivity
  rw [← Real.rpow_mul hbase.le, one_div_mul_cancel hα.ne', Real.rpow_one]

/-- **Proposition 1 Asymptotic Matching Verification**:
With $\alpha$ and $\beta$ defined by Equation (7a) and $a_0$ by Equation (7b), the Gamma
approximation satisfies $\widetilde{b}_0(\alpha) = b_0$ and
$\widetilde{a}_0(\alpha, \beta) = a_0$. -/
theorem prop1_asymptoticMatching_satisfied {N : ℕ} {m : ℝ} {Ω μ : ℕ → ℝ}
    (hN : 1 ≤ N) (hm : 0 < m) (hΩ₁ : 0 < Ω 1)
    (hΩ : ∀ k ∈ Finset.Icc 2 N, 0 < Ω k)
    (hμ : ∀ k ∈ Finset.Icc 2 N, (μ k) ^ 2 < 1) :
    gammaAsymptoticExponent (gammaShapeAlpha N m) = asymptoticExponentB0 N m ∧
      gammaAsymptoticCoeff (gammaShapeAlpha N m) (gammaScaleBeta N m Ω μ) =
        asymptoticCoeffA0 N m Ω μ := by
  rw [asymptoticMatching_iff (gammaShapeAlpha_pos hN hm)
    (gammaScaleBeta_pos hN hm hΩ₁ hΩ hμ) (asymptoticCoeffA0_pos hm hΩ₁ hΩ hμ)]
  exact ⟨gammaShapeAlpha_eq_asymptoticExponentB0 N m, rfl⟩

/-- With $\alpha$ and $\beta$ defined by Equation (7a), the Gamma asymptotic CDF
$\widetilde{F}_{g_{\mathrm{FAS}}}^{\mathrm{asymp}}(x)$ is identically the FAS asymptotic CDF
$a_0 x^{m N}$ of Equation (11). -/
theorem gammaAsymptoticCDF_eq_fasAsymptoticCDF {N : ℕ} {m : ℝ} {Ω μ : ℕ → ℝ}
    (hN : 1 ≤ N) (hm : 0 < m) (hΩ₁ : 0 < Ω 1)
    (hΩ : ∀ k ∈ Finset.Icc 2 N, 0 < Ω k)
    (hμ : ∀ k ∈ Finset.Icc 2 N, (μ k) ^ 2 < 1) (x : ℝ) :
    gammaAsymptoticCDF (gammaShapeAlpha N m) (gammaScaleBeta N m Ω μ) x =
      fasAsymptoticCDF N m Ω μ x := by
  rw [gammaAsymptoticCDF_def, fasAsymptoticCDF_def,
    (prop1_asymptoticMatching_satisfied hN hm hΩ₁ hΩ hμ).2, gammaShapeAlpha_def]

/-- **Proposition 1, Equation (6) (`\label{Propos1}`, `\label{eqs6}`)**:
Closed-form outage probability approximation
$$\widehat{P}_{\mathrm{out}}(\gamma_{\mathrm{th}}) =
  \frac{\Upsilon\!\left(\alpha, \frac{\gamma_{\mathrm{th}}}{\beta \overline{\gamma}}\right)}
    {\Gamma(\alpha)}$$
for an $N$-port FAS undergoing correlated Nakagami-$m$ fading. -/
def outageProbApprox (N : ℕ) (m : ℝ) (Ω μ : ℕ → ℝ) (γ_th γ_bar : ℝ) : ℝ :=
  TauCeti.lowerIncompleteGamma (gammaShapeAlpha N m)
    (γ_th / (gammaScaleBeta N m Ω μ * γ_bar)) / Real.Gamma (gammaShapeAlpha N m)

theorem outageProbApprox_def (N : ℕ) (m : ℝ) (Ω μ : ℕ → ℝ) (γ_th γ_bar : ℝ) :
    outageProbApprox N m Ω μ γ_th γ_bar =
      TauCeti.lowerIncompleteGamma (gammaShapeAlpha N m)
        (γ_th / (gammaScaleBeta N m Ω μ * γ_bar)) / Real.Gamma (gammaShapeAlpha N m) := by
  unfold outageProbApprox
  rfl

/-- Identification of `outageProbApprox` with `TauCeti.regularizedGamma`. -/
theorem outageProbApprox_eq_regularizedGamma (N : ℕ) (m : ℝ) (Ω μ : ℕ → ℝ) (γ_th γ_bar : ℝ) :
    outageProbApprox N m Ω μ γ_th γ_bar =
      TauCeti.regularizedGamma (gammaShapeAlpha N m)
        (γ_th / (gammaScaleBeta N m Ω μ * γ_bar)) := by
  rw [outageProbApprox, TauCeti.regularizedGamma_eq_div]

/-- Final step of Appendix A (line 454):
$\widehat{P}_{\mathrm{out}}(\gamma_{\mathrm{th}}) =
\widetilde{F}_{g_{\mathrm{FAS}}}\!\left(\frac{\gamma_{\mathrm{th}}}{\overline{\gamma}}\right)$. -/
theorem outageProbApprox_eq_gammaApproxCDF (N : ℕ) (m : ℝ) (Ω μ : ℕ → ℝ) (γ_th γ_bar : ℝ) :
    outageProbApprox N m Ω μ γ_th γ_bar =
      gammaApproxCDF (gammaShapeAlpha N m) (gammaScaleBeta N m Ω μ) (γ_th / γ_bar) := by
  unfold outageProbApprox gammaApproxCDF
  rw [div_div, mul_comm _ γ_bar]

/-- Identification of Proposition 1's outage probability approximation with the cumulative
distribution function of the canonical Gamma measure
`ProbabilityTheory.gammaMeasure (gammaShapeAlpha N m) (gammaScaleBeta N m Ω μ)⁻¹`. -/
theorem outageProbApprox_eq_cdf_gammaMeasure
    {N : ℕ} {m : ℝ} {Ω μ : ℕ → ℝ}
    (hN : 1 ≤ N) (hm : 0 < m) (hΩ₁ : 0 < Ω 1)
    (hΩ : ∀ k ∈ Finset.Icc 2 N, 0 < Ω k)
    (hμ : ∀ k ∈ Finset.Icc 2 N, (μ k) ^ 2 < 1) (γ_th γ_bar : ℝ) :
    outageProbApprox N m Ω μ γ_th γ_bar =
      cdf (gammaMeasure (gammaShapeAlpha N m) (gammaScaleBeta N m Ω μ)⁻¹) (γ_th / γ_bar) := by
  rw [outageProbApprox_eq_gammaApproxCDF,
    gammaApproxCDF_eq_cdf_gammaMeasure (gammaShapeAlpha_pos hN hm)
      (gammaScaleBeta_pos hN hm hΩ₁ hΩ hμ)]

/-- Identification of Proposition 1's outage probability approximation with the cumulative
distribution function of the scale-parameterized Gamma measure
`gammaScaleMeasure (gammaShapeAlpha N m) (gammaScaleBeta N m Ω μ * γ_bar)`. -/
theorem outageProbApprox_eq_cdf_gammaScaleMeasure
    {N : ℕ} {m : ℝ} {Ω μ : ℕ → ℝ}
    (hN : 1 ≤ N) (hm : 0 < m) (hΩ₁ : 0 < Ω 1)
    (hΩ : ∀ k ∈ Finset.Icc 2 N, 0 < Ω k)
    (hμ : ∀ k ∈ Finset.Icc 2 N, (μ k) ^ 2 < 1)
    (γ_th : ℝ) {γ_bar : ℝ} (hγ_bar : 0 < γ_bar) :
    outageProbApprox N m Ω μ γ_th γ_bar =
      cdf (gammaScaleMeasure (gammaShapeAlpha N m) (gammaScaleBeta N m Ω μ * γ_bar)) γ_th := by
  rw [outageProbApprox_eq_regularizedGamma,
    cdf_gammaScaleMeasure_eq (gammaShapeAlpha_pos hN hm)
      (mul_pos (gammaScaleBeta_pos hN hm hΩ₁ hΩ hμ) hγ_bar)]

/-- Scaling representation of Proposition 1's outage probability approximation as the CDF of
$\overline{\gamma} \cdot \widetilde{g}_{\mathrm{FAS}}$, where
$\widetilde{g}_{\mathrm{FAS}} \sim \mathrm{Gamma}(\alpha, \beta)$ is the matched Gamma
channel-gain approximation (`gammaScaleMeasure`). -/
theorem outageProbApprox_eq_cdf_map_gammaScaleMeasure
    {N : ℕ} {m : ℝ} {Ω μ : ℕ → ℝ}
    (hN : 1 ≤ N) (hm : 0 < m) (hΩ₁ : 0 < Ω 1)
    (hΩ : ∀ k ∈ Finset.Icc 2 N, 0 < Ω k)
    (hμ : ∀ k ∈ Finset.Icc 2 N, (μ k) ^ 2 < 1)
    (γ_th : ℝ) {γ_bar : ℝ} (hγ_bar : 0 < γ_bar) :
    outageProbApprox N m Ω μ γ_th γ_bar =
      cdf ((gammaScaleMeasure (gammaShapeAlpha N m) (gammaScaleBeta N m Ω μ)).map (γ_bar * ·))
        γ_th := by
  rw [gammaScaleMeasure_map_const_mul hγ_bar, mul_comm γ_bar,
    outageProbApprox_eq_cdf_gammaScaleMeasure hN hm hΩ₁ hΩ hμ γ_th hγ_bar]

/-- **Proposition 1 (Small-$x$ Asymptotic Equivalence to Equation 11)**:
As $x = \gamma_{\mathrm{th}} / \overline{\gamma} \to 0^+$, Proposition 1's closed-form outage
probability approximation Equation (6) satisfies
$$\lim_{x \to 0^+} \frac{\widehat{P}_{\mathrm{out}}(x \overline{\gamma})}{a_0 x^{m N}} = 1.$$ -/
theorem prop1_tendsto_outageProbApprox_div_fasAsymptoticCDF
    {N : ℕ} {m : ℝ} {Ω μ : ℕ → ℝ} {γ_bar : ℝ}
    (hN : 1 ≤ N) (hm : 0 < m) (hΩ₁ : 0 < Ω 1)
    (hΩ : ∀ k ∈ Finset.Icc 2 N, 0 < Ω k)
    (hμ : ∀ k ∈ Finset.Icc 2 N, (μ k) ^ 2 < 1) (hγ_bar : 0 < γ_bar) :
    Tendsto
      (fun x : ℝ ↦
        outageProbApprox N m Ω μ (x * γ_bar) γ_bar / fasAsymptoticCDF N m Ω μ x)
      (𝓝[>] 0) (𝓝 1) := by
  have hlim := tendsto_gammaApproxCDF_div_gammaAsymptoticCDF
    (gammaShapeAlpha_pos hN hm) (gammaScaleBeta_pos hN hm hΩ₁ hΩ hμ)
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x _
  rw [outageProbApprox_eq_gammaApproxCDF, mul_div_cancel_right₀ x hγ_bar.ne',
    gammaAsymptoticCDF_eq_fasAsymptoticCDF hN hm hΩ₁ hΩ hμ]

/-- **Proposition 1 (Asymptotic Equivalence to Appendix A Equation 10)**:
As $x = \gamma_{\mathrm{th}} / \overline{\gamma} \to 0^+$, Proposition 1's closed-form outage
probability approximation Equation (6) is asymptotically equivalent to the closed-form integral
evaluation Equation (10):
$$\lim_{x \to 0^+}
  \frac{\widehat{P}_{\mathrm{out}}(x \overline{\gamma})}
    {P_{\mathrm{out}}^{\mathrm{Eq10}}(x \overline{\gamma})} = 1.$$ -/
theorem prop1_tendsto_outageProbApprox_div_approxOutageClosedFormEq10
    {N : ℕ} {m : ℝ} {Ω μ : ℕ → ℝ} {γ_bar : ℝ}
    (hN : 1 ≤ N) (hm : 0 < m) (hΩ₁ : 0 < Ω 1)
    (hΩ : ∀ k ∈ Finset.Icc 2 N, 0 < Ω k)
    (hμ : ∀ k ∈ Finset.Icc 2 N, (μ k) ^ 2 < 1) (hγ_bar : 0 < γ_bar) :
    Tendsto
      (fun x : ℝ ↦
        outageProbApprox N m Ω μ (x * γ_bar) γ_bar /
          approxOutageClosedFormEq10 N m Ω μ (x * γ_bar) γ_bar)
      (𝓝[>] 0) (𝓝 1) := by
  have hnum := prop1_tendsto_outageProbApprox_div_fasAsymptoticCDF hN hm hΩ₁ hΩ hμ hγ_bar
  have hden := tendsto_approxOutageClosedFormEq10_div_fasAsymptoticCDF hN hm hΩ₁ hΩ hμ hγ_bar
  have hquot := hnum.div hden one_ne_zero
  rw [div_one] at hquot
  refine hquot.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  exact div_div_div_cancel_right₀ (fasAsymptoticCDF_pos hm hΩ₁ hΩ hμ hx).ne' _ _

/-- **Proposition 1 (Asymptotic Equivalence to the Exact Outage Probability Equation 4)**:
As $x = \gamma_{\mathrm{th}} / \overline{\gamma} \to 0^+$, Proposition 1's closed-form outage
probability approximation Equation (6) is asymptotically equivalent to the exact single-integral
outage probability Equation (4):
$$\lim_{x \to 0^+}
  \frac{\widehat{P}_{\mathrm{out}}(x \overline{\gamma})}
    {P_{\mathrm{out}}^{\mathrm{exact}}(x \overline{\gamma})} = 1.$$ -/
theorem prop1_tendsto_outageProbApprox_div_exactOutageProb
    {N : ℕ} {m : ℝ} {Ω μ : ℕ → ℝ} {γ_bar : ℝ}
    (hN : 1 ≤ N) (hm : 0 < m) (hΩ₁ : 0 < Ω 1)
    (hΩ : ∀ k ∈ Finset.Icc 2 N, 0 < Ω k)
    (hμ : ∀ k ∈ Finset.Icc 2 N, (μ k) ^ 2 < 1) (hγ_bar : 0 < γ_bar) :
    Tendsto
      (fun x : ℝ ↦
        outageProbApprox N m Ω μ (x * γ_bar) γ_bar /
          exactOutageProb N m Ω μ (x * γ_bar) γ_bar)
      (𝓝[>] 0) (𝓝 1) := by
  have hnum := prop1_tendsto_outageProbApprox_div_fasAsymptoticCDF hN hm hΩ₁ hΩ hμ hγ_bar
  have hden := tendsto_exactOutageProb_div_fasAsymptoticCDF hN hm hΩ₁ hΩ hμ hγ_bar
  have hquot := hnum.div hden one_ne_zero
  rw [div_one] at hquot
  refine hquot.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  exact div_div_div_cancel_right₀ (fasAsymptoticCDF_pos hm hΩ₁ hΩ hμ hx).ne' _ _

/-- For a single-port FAS ($N = 1$), the asymptotic matching scale parameter evaluates to
$\beta = \Omega_1^2 / m$. -/
theorem gammaScaleBeta_one_port {m : ℝ} {Ω μ : ℕ → ℝ} (hm : 0 < m) (hΩ₁ : 0 < Ω 1) :
    gammaScaleBeta 1 m Ω μ = (Ω 1) ^ 2 / m := by
  unfold gammaScaleBeta gammaShapeAlpha
  simp only [Nat.cast_one, mul_one, asymptoticCoeffA0_one_port]
  have hm_pow : m ^ (m - 1) * m = m ^ m := by
    rw [← Real.rpow_add_one hm.ne' (m - 1)]
    congr 1
    ring
  have hG_ne : Real.Gamma m ≠ 0 := (Real.Gamma_pos_of_pos hm).ne'
  have hΩ_ne : (Ω 1) ^ (2 * m) ≠ 0 := (Real.rpow_pos_of_pos hΩ₁ (2 * m)).ne'
  have hΩ_pow : (Ω 1) ^ (2 * m) = ((Ω 1) ^ 2) ^ m := by
    rw [← Real.rpow_two (Ω 1), ← Real.rpow_mul hΩ₁.le]
  have hinner :
      1 / (Real.Gamma m * (m ^ (m - 1) / (Real.Gamma m * (Ω 1) ^ (2 * m))) * m) =
        ((Ω 1) ^ 2 / m) ^ m := by
    have h1 :
        Real.Gamma m * (m ^ (m - 1) / (Real.Gamma m * (Ω 1) ^ (2 * m))) * m =
          (m ^ (m - 1) * m) / (Ω 1) ^ (2 * m) := by
      field_simp
    rw [h1, hm_pow, one_div_div, hΩ_pow, ← Real.div_rpow (sq_nonneg (Ω 1)) hm.le]
  rw [hinner, ← Real.rpow_mul (div_pos (sq_pos_of_pos hΩ₁) hm).le,
    mul_one_div_cancel hm.ne', Real.rpow_one]

/-- For a single-port system ($N = 1$), Proposition 1's approximation Equation (6) is
**identically equal** to the exact outage probability Equation (4) at every threshold
$\gamma_{\mathrm{th}} \ge 0$ and average SNR $\overline{\gamma} > 0$. -/
theorem prop1_outageProbApprox_one_port_eq_exactOutageProb
    {m : ℝ} {Ω μ : ℕ → ℝ} {γ_th γ_bar : ℝ}
    (hm : 0 < m) (hΩ₁ : 0 < Ω 1) (hγ_th : 0 ≤ γ_th) (hγ_bar : 0 < γ_bar) :
    outageProbApprox 1 m Ω μ γ_th γ_bar = exactOutageProb 1 m Ω μ γ_th γ_bar := by
  rw [outageProbApprox_eq_regularizedGamma, exactOutageProb_one_port hm hΩ₁ hγ_th hγ_bar,
    gammaShapeAlpha_def, Nat.cast_one, mul_one, gammaScaleBeta_one_port hm hΩ₁]
  congr 1
  have hm_ne : m ≠ 0 := hm.ne'
  field_simp

/-- **Remark 1 (`\label{remark1}`, lines 267–269 of `MainR1.tex`)**:
For every multi-port FAS ($N \ge 2$) and nonzero normalized antenna length $W \ne 0$, Jake's
spatial correlation model (Equation (5)) satisfies $\mu^2 < 1$ strictly, ensuring Proposition 1's
Gamma approximation parameters $a_0 > 0$ and $\beta > 0$ are strictly positive without evaluating
involved joint-fading integrals. -/
theorem remark1_spatialCorrelation_valid
    {N : ℕ} (hN : 2 ≤ N) {W : ℝ} (hW : W ≠ 0) {m : ℝ} (hm : 0 < m)
    {Ω : ℕ → ℝ} (hΩ₁ : 0 < Ω 1) (hΩ : ∀ k ∈ Finset.Icc 2 N, 0 < Ω k) :
    let μ : ℕ → ℝ := fun _ ↦ spatialCorrelation N W
    spatialCorrelationSq N W < 1 ∧
      0 < asymptoticCoeffA0 N m Ω μ ∧
      0 < gammaScaleBeta N m Ω μ := by
  dsimp only
  have hμ_sq : spatialCorrelationSq N W < 1 := spatialCorrelationSq_lt_one hN hW
  have hμ : ∀ k ∈ Finset.Icc 2 N, (spatialCorrelation N W) ^ 2 < 1 := fun _ _ ↦ by
    rw [sq_spatialCorrelation]
    exact hμ_sq
  have hN1 : 1 ≤ N := by omega
  exact ⟨hμ_sq, asymptoticCoeffA0_pos hm hΩ₁ hΩ hμ, gammaScaleBeta_pos hN1 hm hΩ₁ hΩ hμ⟩

/-! ### Section III Proposition 2 (Equation 8) and Remark 2 (Diversity Order) -/

/-- **Proposition 2, Equation (8) (`\label{Propos2}`, `\label{eq8}`)**:
High-SNR asymptotic outage probability expression
$$P_{\mathrm{out}}^{\infty}(\gamma_{\mathrm{th}}) =
  \frac{\left(\frac{\gamma_{\mathrm{th}}}{\beta \overline{\gamma}}\right)^\alpha}
    {\alpha\,\Gamma(\alpha)}$$
for an $N$-port FAS undergoing correlated Nakagami-$m$ fading. -/
def asymptoticOutageProb (N : ℕ) (m : ℝ) (Ω μ : ℕ → ℝ) (γ_th γ_bar : ℝ) : ℝ :=
  (γ_th / (gammaScaleBeta N m Ω μ * γ_bar)) ^ (gammaShapeAlpha N m) /
    (gammaShapeAlpha N m * Real.Gamma (gammaShapeAlpha N m))

theorem asymptoticOutageProb_def (N : ℕ) (m : ℝ) (Ω μ : ℕ → ℝ) (γ_th γ_bar : ℝ) :
    asymptoticOutageProb N m Ω μ γ_th γ_bar =
      (γ_th / (gammaScaleBeta N m Ω μ * γ_bar)) ^ (gammaShapeAlpha N m) /
        (gammaShapeAlpha N m * Real.Gamma (gammaShapeAlpha N m)) := by
  unfold asymptoticOutageProb
  rfl

/-- Exact algebraic equivalence between Proposition 2's asymptotic outage probability Equation (8)
and the Appendix A power-law CDF $a_0 (\gamma_{\mathrm{th}} / \overline{\gamma})^{m N}$. -/
theorem asymptoticOutageProb_eq_fasAsymptoticCDF
    {N : ℕ} {m : ℝ} {Ω μ : ℕ → ℝ} {γ_th γ_bar : ℝ}
    (hN : 1 ≤ N) (hm : 0 < m) (hΩ₁ : 0 < Ω 1)
    (hΩ : ∀ k ∈ Finset.Icc 2 N, 0 < Ω k)
    (hμ : ∀ k ∈ Finset.Icc 2 N, (μ k) ^ 2 < 1)
    (hγ_th : 0 ≤ γ_th) (hγ_bar : 0 < γ_bar) :
    asymptoticOutageProb N m Ω μ γ_th γ_bar =
      fasAsymptoticCDF N m Ω μ (γ_th / γ_bar) := by
  have hα : 0 < gammaShapeAlpha N m := gammaShapeAlpha_pos hN hm
  have hβ : 0 < gammaScaleBeta N m Ω μ := gammaScaleBeta_pos hN hm hΩ₁ hΩ hμ
  have hG : 0 < Real.Gamma (gammaShapeAlpha N m) := Real.Gamma_pos_of_pos hα
  rw [asymptoticOutageProb_def, fasAsymptoticCDF_def]
  have hdiv :
      γ_th / (gammaScaleBeta N m Ω μ * γ_bar) =
        (γ_th / γ_bar) / gammaScaleBeta N m Ω μ := by
    rw [div_div, mul_comm]
  rw [hdiv, Real.div_rpow (div_nonneg hγ_th hγ_bar.le) hβ.le,
    gammaScaleBeta_rpow_alpha hN hm hΩ₁ hΩ hμ, gammaShapeAlpha_def]
  have hα_ne : m * (N : ℝ) ≠ 0 := hα.ne'
  have hG_ne : Real.Gamma (m * (N : ℝ)) ≠ 0 := hG.ne'
  have ha₀_ne : asymptoticCoeffA0 N m Ω μ ≠ 0 := (asymptoticCoeffA0_pos hm hΩ₁ hΩ hμ).ne'
  field_simp

/-- Global non-asymptotic upper bound $\widehat{P}_{\mathrm{out}}(\gamma_{\mathrm{th}}) \le
P_{\mathrm{out}}^{\infty}(\gamma_{\mathrm{th}})$ comparing Proposition 1 (Equation 6) and
Proposition 2 (Equation 8). -/
theorem prop2_outageProbApprox_le_asymptoticOutageProb
    {N : ℕ} {m : ℝ} {Ω μ : ℕ → ℝ} {γ_th γ_bar : ℝ}
    (hN : 1 ≤ N) (hm : 0 < m) (hΩ₁ : 0 < Ω 1)
    (hΩ : ∀ k ∈ Finset.Icc 2 N, 0 < Ω k)
    (hμ : ∀ k ∈ Finset.Icc 2 N, (μ k) ^ 2 < 1)
    (hγ_th : 0 ≤ γ_th) (hγ_bar : 0 < γ_bar) :
    outageProbApprox N m Ω μ γ_th γ_bar ≤
      asymptoticOutageProb N m Ω μ γ_th γ_bar := by
  have hα : 0 < gammaShapeAlpha N m := gammaShapeAlpha_pos hN hm
  have hβ : 0 < gammaScaleBeta N m Ω μ := gammaScaleBeta_pos hN hm hΩ₁ hΩ hμ
  have hG : 0 < Real.Gamma (gammaShapeAlpha N m) := Real.Gamma_pos_of_pos hα
  have hx : 0 ≤ γ_th / (gammaScaleBeta N m Ω μ * γ_bar) :=
    div_nonneg hγ_th (mul_pos hβ hγ_bar).le
  unfold outageProbApprox asymptoticOutageProb
  rw [← div_div (_ ^ _)]
  exact div_le_div_of_nonneg_right (lowerIncompleteGamma_le_rpow_div hα hx) hG.le

/-- Global non-asymptotic lower bound
$\exp\!\left(-\frac{\gamma_{\mathrm{th}}}{\beta \overline{\gamma}}\right)
P_{\mathrm{out}}^{\infty}(\gamma_{\mathrm{th}}) \le
\widehat{P}_{\mathrm{out}}(\gamma_{\mathrm{th}})$ comparing Proposition 2 (Equation 8) and
Proposition 1 (Equation 6). -/
theorem prop2_exp_neg_mul_asymptoticOutageProb_le_outageProbApprox
    {N : ℕ} {m : ℝ} {Ω μ : ℕ → ℝ} {γ_th γ_bar : ℝ}
    (hN : 1 ≤ N) (hm : 0 < m) (hΩ₁ : 0 < Ω 1)
    (hΩ : ∀ k ∈ Finset.Icc 2 N, 0 < Ω k)
    (hμ : ∀ k ∈ Finset.Icc 2 N, (μ k) ^ 2 < 1)
    (hγ_th : 0 ≤ γ_th) (hγ_bar : 0 < γ_bar) :
    Real.exp (-(γ_th / (gammaScaleBeta N m Ω μ * γ_bar))) *
      asymptoticOutageProb N m Ω μ γ_th γ_bar ≤
    outageProbApprox N m Ω μ γ_th γ_bar := by
  have hα : 0 < gammaShapeAlpha N m := gammaShapeAlpha_pos hN hm
  have hβ : 0 < gammaScaleBeta N m Ω μ := gammaScaleBeta_pos hN hm hΩ₁ hΩ hμ
  have hG : 0 < Real.Gamma (gammaShapeAlpha N m) := Real.Gamma_pos_of_pos hα
  have hx : 0 ≤ γ_th / (gammaScaleBeta N m Ω μ * γ_bar) :=
    div_nonneg hγ_th (mul_pos hβ hγ_bar).le
  unfold outageProbApprox asymptoticOutageProb
  rw [← div_div (_ ^ _), ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (exp_neg_mul_rpow_div_le_lowerIncompleteGamma hα hx) hG.le

/-- **Proposition 2 (High-SNR Asymptotic Equivalence as $\overline{\gamma} \to \infty$)**:
Using $\Upsilon(a, x) \simeq x^a / a$ as $x = \frac{\gamma_{\mathrm{th}}}{\beta \overline{\gamma}}
\to 0$ (line 278 of `MainR1.tex`), Proposition 1's outage probability approximation Equation (6)
is asymptotically equivalent to Equation (8) as $\overline{\gamma} \to \infty$:
$$\lim_{\overline{\gamma} \to \infty}
  \frac{\widehat{P}_{\mathrm{out}}(\gamma_{\mathrm{th}})}
    {P_{\mathrm{out}}^{\infty}(\gamma_{\mathrm{th}})} = 1.$$ -/
theorem prop2_tendsto_outageProbApprox_div_asymptoticOutageProb_atTop
    {N : ℕ} {m : ℝ} {Ω μ : ℕ → ℝ} {γ_th : ℝ}
    (hN : 1 ≤ N) (hm : 0 < m) (hΩ₁ : 0 < Ω 1)
    (hΩ : ∀ k ∈ Finset.Icc 2 N, 0 < Ω k)
    (hμ : ∀ k ∈ Finset.Icc 2 N, (μ k) ^ 2 < 1) (hγ_th : 0 < γ_th) :
    Tendsto
      (fun γ_bar : ℝ ↦
        outageProbApprox N m Ω μ γ_th γ_bar /
          asymptoticOutageProb N m Ω μ γ_th γ_bar)
      atTop (𝓝 1) := by
  have hα : 0 < gammaShapeAlpha N m := gammaShapeAlpha_pos hN hm
  have hβ : 0 < gammaScaleBeta N m Ω μ := gammaScaleBeta_pos hN hm hΩ₁ hΩ hμ
  have hscale :
      Tendsto (fun γ_bar : ℝ ↦ γ_th / (gammaScaleBeta N m Ω μ * γ_bar)) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h1 : Tendsto (fun γ_bar : ℝ ↦ gammaScaleBeta N m Ω μ * γ_bar) atTop atTop :=
        Tendsto.const_mul_atTop hβ tendsto_id
      exact tendsto_const_nhds.div_atTop h1
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with γ_bar hγ_bar
      exact div_pos hγ_th (mul_pos hβ hγ_bar)
  have hlim := (Real.tendsto_lowerIncompleteGamma_div_rpow_nhdsGT_zero hα).comp hscale
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with γ_bar _
  dsimp only [Function.comp_apply]
  unfold outageProbApprox asymptoticOutageProb
  rw [← div_div (_ ^ _)]
  exact (div_div_div_cancel_right₀ (Real.Gamma_pos_of_pos hα).ne' _ _).symm

/-- **Proposition 2 (High-SNR Asymptotic Equivalence of the Exact Outage Probability Eq. 4)**:
As $\overline{\gamma} \to \infty$, the exact single-integral outage probability Equation (4) is
also asymptotically equivalent to Proposition 2's closed-form expression Equation (8):
$$\lim_{\overline{\gamma} \to \infty}
  \frac{P_{\mathrm{out}}^{\mathrm{exact}}(\gamma_{\mathrm{th}})}
    {P_{\mathrm{out}}^{\infty}(\gamma_{\mathrm{th}})} = 1.$$ -/
theorem prop2_tendsto_exactOutageProb_div_asymptoticOutageProb_atTop
    {N : ℕ} {m : ℝ} {Ω μ : ℕ → ℝ} {γ_th : ℝ}
    (hN : 1 ≤ N) (hm : 0 < m) (hΩ₁ : 0 < Ω 1)
    (hΩ : ∀ k ∈ Finset.Icc 2 N, 0 < Ω k)
    (hμ : ∀ k ∈ Finset.Icc 2 N, (μ k) ^ 2 < 1) (hγ_th : 0 < γ_th) :
    Tendsto
      (fun γ_bar : ℝ ↦
        exactOutageProb N m Ω μ γ_th γ_bar /
          asymptoticOutageProb N m Ω μ γ_th γ_bar)
      atTop (𝓝 1) := by
  have hscale : Tendsto (fun γ_bar : ℝ ↦ γ_th / γ_bar) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_const_nhds.div_atTop tendsto_id) ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with γ_bar hγ_bar
    exact div_pos hγ_th hγ_bar
  have hlim :=
    (tendsto_exactOutageProb_div_fasAsymptoticCDF hN hm hΩ₁ hΩ hμ one_pos).comp hscale
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with γ_bar hγ_bar
  dsimp [Function.comp_apply]
  rw [asymptoticOutageProb_eq_fasAsymptoticCDF hN hm hΩ₁ hΩ hμ hγ_th.le hγ_bar, mul_one]
  congr 1
  rw [exactOutageProb_def, exactOutageProb_def]
  have hsqrt : Real.sqrt (γ_th / γ_bar / 1) = Real.sqrt (γ_th / γ_bar) := by rw [div_one]
  rw [hsqrt]
  congr 1
  refine intervalIntegral.integral_congr fun r₁ _ ↦ ?_
  congr 1
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  congr 2
  have harg :
      2 * m * (γ_th / γ_bar) / ((Ω k) ^ 2 * (1 - (μ k) ^ 2) * 1) =
        2 * m * γ_th / ((Ω k) ^ 2 * (1 - (μ k) ^ 2) * γ_bar) := by
    rw [mul_one, ← mul_div_assoc, div_div, mul_comm γ_bar]
  rw [harg]

/-- **Remark 2 (`\label{remark2}`)**:
Diversity order $G_d = N m$ of an $N$-port fluid antenna system undergoing correlated Nakagami-$m$
fading. -/
def diversityOrder (N : ℕ) (m : ℝ) : ℝ :=
  (N : ℝ) * m

@[simp]
theorem diversityOrder_def (N : ℕ) (m : ℝ) :
    diversityOrder N m = (N : ℝ) * m := by
  unfold diversityOrder
  rfl

theorem diversityOrder_eq_gammaShapeAlpha (N : ℕ) (m : ℝ) :
    diversityOrder N m = gammaShapeAlpha N m :=
  mul_comm (N : ℝ) m

/-- Asymptotic coefficient $G_c = a_0 \gamma_{\mathrm{th}}^{N m}$ in the high-SNR parameterization
$\mathrm{OP}^{\infty} = G_c \overline{\gamma}^{-G_d}$ (Section III, line 270 of `MainR1.tex`). -/
def asymptoticGainCoeff (N : ℕ) (m : ℝ) (Ω μ : ℕ → ℝ) (γ_th : ℝ) : ℝ :=
  asymptoticCoeffA0 N m Ω μ * γ_th ^ (diversityOrder N m)

theorem asymptoticGainCoeff_def (N : ℕ) (m : ℝ) (Ω μ : ℕ → ℝ) (γ_th : ℝ) :
    asymptoticGainCoeff N m Ω μ γ_th =
      asymptoticCoeffA0 N m Ω μ * γ_th ^ (diversityOrder N m) := by
  unfold asymptoticGainCoeff
  rfl

/-- High-SNR power-law representation $\mathrm{OP}^{\infty}(\gamma_{\mathrm{th}}) =
G_c \overline{\gamma}^{-G_d}$ with diversity order $G_d = N m$ (Section III, line 270 &
Remark 2). -/
theorem asymptoticOutageProb_eq_asymptoticGainCoeff_mul_rpow_neg_diversityOrder
    {N : ℕ} {m : ℝ} {Ω μ : ℕ → ℝ} {γ_th γ_bar : ℝ}
    (hN : 1 ≤ N) (hm : 0 < m) (hΩ₁ : 0 < Ω 1)
    (hΩ : ∀ k ∈ Finset.Icc 2 N, 0 < Ω k)
    (hμ : ∀ k ∈ Finset.Icc 2 N, (μ k) ^ 2 < 1)
    (hγ_th : 0 ≤ γ_th) (hγ_bar : 0 < γ_bar) :
    asymptoticOutageProb N m Ω μ γ_th γ_bar =
      asymptoticGainCoeff N m Ω μ γ_th * γ_bar ^ (-diversityOrder N m) := by
  rw [asymptoticOutageProb_eq_fasAsymptoticCDF hN hm hΩ₁ hΩ hμ hγ_th hγ_bar, fasAsymptoticCDF_def]
  unfold asymptoticGainCoeff diversityOrder
  rw [mul_comm (N : ℝ) m, Real.div_rpow hγ_th hγ_bar.le, Real.rpow_neg hγ_bar.le,
    div_eq_mul_inv, mul_assoc]

/-- **Remark 2 (High-SNR Log-Slope Characterization of Diversity Order $G_d = N m$)**:
The diversity order $G_d = N m$ is the asymptotic negative log-slope of the outage probability
with respect to the average transmit SNR $\overline{\gamma}$:
$$\lim_{\overline{\gamma} \to \infty}
  \frac{-\ln P_{\mathrm{out}}^{\infty}(\gamma_{\mathrm{th}})}{\ln \overline{\gamma}} = N m.$$ -/
theorem remark2_tendsto_neg_log_asymptoticOutageProb_div_log_atTop
    {N : ℕ} {m : ℝ} {Ω μ : ℕ → ℝ} {γ_th : ℝ}
    (hN : 1 ≤ N) (hm : 0 < m) (hΩ₁ : 0 < Ω 1)
    (hΩ : ∀ k ∈ Finset.Icc 2 N, 0 < Ω k)
    (hμ : ∀ k ∈ Finset.Icc 2 N, (μ k) ^ 2 < 1) (hγ_th : 0 < γ_th) :
    Tendsto
      (fun γ_bar : ℝ ↦
        -Real.log (asymptoticOutageProb N m Ω μ γ_th γ_bar) / Real.log γ_bar)
      atTop (𝓝 (diversityOrder N m)) := by
  let Gc : ℝ := asymptoticGainCoeff N m Ω μ γ_th
  have hGc_pos : 0 < Gc :=
    mul_pos (asymptoticCoeffA0_pos hm hΩ₁ hΩ hμ) (Real.rpow_pos_of_pos hγ_th _)
  have hlog_atTop : Tendsto Real.log atTop atTop := Real.tendsto_log_atTop
  have hterm1 : Tendsto (fun γ_bar : ℝ ↦ -Real.log Gc / Real.log γ_bar) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlog_atTop
  have hlim :
      Tendsto (fun γ_bar : ℝ ↦ -Real.log Gc / Real.log γ_bar + diversityOrder N m)
        atTop (𝓝 (diversityOrder N m)) := by
    simpa using hterm1.add tendsto_const_nhds
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with γ_bar hγ_bar
  have hγ_pos : 0 < γ_bar := zero_lt_one.trans hγ_bar
  have hlog_pos : 0 < Real.log γ_bar := Real.log_pos hγ_bar
  rw [asymptoticOutageProb_eq_asymptoticGainCoeff_mul_rpow_neg_diversityOrder
    hN hm hΩ₁ hΩ hμ hγ_th.le hγ_pos,
    Real.log_mul hGc_pos.ne' (Real.rpow_pos_of_pos hγ_pos _).ne',
    Real.log_rpow hγ_pos]
  have hlog_ne : Real.log γ_bar ≠ 0 := hlog_pos.ne'
  dsimp [Gc]
  field_simp
  ring

/-- Strict monotonicity of the diversity order $G_d = N m$ with respect to the number of ports $N$
when $m > 0$ (Section III Remark 2 and Section IV). -/
theorem diversityOrder_strictMono_ports {m : ℝ} (hm : 0 < m) :
    StrictMono (fun N : ℕ ↦ diversityOrder N m) := by
  intro N₁ N₂ hN
  unfold diversityOrder
  exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hN) hm

/-- Strict monotonicity of the diversity order $G_d = N m$ with respect to the fading severity
parameter $m$ when $N \ge 1$ (Section III Remark 2 and Section IV Fig. 3). -/
theorem diversityOrder_strictMono_fading {N : ℕ} (hN : 1 ≤ N) :
    StrictMono (fun m : ℝ ↦ diversityOrder N m) := by
  intro m₁ m₂ hm
  unfold diversityOrder
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  exact mul_lt_mul_of_pos_left hm hN_pos

/-! ### Section IV: Monotonicity, AWGN Limit, NMSE Goodness-of-Fit, and Non-Vacuity -/

/-- Section IV (Fig. 4): Proposition 1's outage probability approximation
$\widehat{P}_{\mathrm{out}}(\gamma_{\mathrm{th}})$ is strictly increasing in the outage threshold
$\gamma_{\mathrm{th}}$ on $[0, \infty)$. -/
theorem strictMonoOn_outageProbApprox_threshold
    {N : ℕ} {m : ℝ} {Ω μ : ℕ → ℝ} {γ_bar : ℝ}
    (hN : 1 ≤ N) (hm : 0 < m) (hΩ₁ : 0 < Ω 1)
    (hΩ : ∀ k ∈ Finset.Icc 2 N, 0 < Ω k)
    (hμ : ∀ k ∈ Finset.Icc 2 N, (μ k) ^ 2 < 1) (hγ_bar : 0 < γ_bar) :
    StrictMonoOn (fun γ_th : ℝ ↦ outageProbApprox N m Ω μ γ_th γ_bar) (Ici 0) := by
  intro u hu v hv huv
  have hα : 0 < gammaShapeAlpha N m := gammaShapeAlpha_pos hN hm
  have hβ : 0 < gammaScaleBeta N m Ω μ := gammaScaleBeta_pos hN hm hΩ₁ hΩ hμ
  have hdenom : 0 < gammaScaleBeta N m Ω μ * γ_bar := mul_pos hβ hγ_bar
  dsimp only
  rw [outageProbApprox_eq_regularizedGamma, outageProbApprox_eq_regularizedGamma]
  exact TauCeti.strictMonoOn_regularizedGamma hα
    (div_nonneg hu hdenom.le) (div_nonneg hv hdenom.le)
    ((div_lt_div_iff_of_pos_right hdenom).mpr huv)

/-- Section IV (Fig. 1): Proposition 1's outage probability approximation
$\widehat{P}_{\mathrm{out}}(\gamma_{\mathrm{th}})$ is strictly decreasing in the average transmit
SNR $\overline{\gamma}$ on $(0, \infty)$ for any fixed positive threshold
$\gamma_{\mathrm{th}} > 0$. -/
theorem strictAntiOn_outageProbApprox_avgSNR
    {N : ℕ} {m : ℝ} {Ω μ : ℕ → ℝ} {γ_th : ℝ}
    (hN : 1 ≤ N) (hm : 0 < m) (hΩ₁ : 0 < Ω 1)
    (hΩ : ∀ k ∈ Finset.Icc 2 N, 0 < Ω k)
    (hμ : ∀ k ∈ Finset.Icc 2 N, (μ k) ^ 2 < 1) (hγ_th : 0 < γ_th) :
    StrictAntiOn (fun γ_bar : ℝ ↦ outageProbApprox N m Ω μ γ_th γ_bar) (Ioi 0) := by
  intro u (hu : 0 < u) v (hv : 0 < v) huv
  have hα : 0 < gammaShapeAlpha N m := gammaShapeAlpha_pos hN hm
  have hβ : 0 < gammaScaleBeta N m Ω μ := gammaScaleBeta_pos hN hm hΩ₁ hΩ hμ
  dsimp only
  rw [outageProbApprox_eq_regularizedGamma, outageProbApprox_eq_regularizedGamma]
  refine TauCeti.strictMonoOn_regularizedGamma hα
    (div_pos hγ_th (mul_pos hβ hv)).le (div_pos hγ_th (mul_pos hβ hu)).le ?_
  exact div_lt_div_of_pos_left hγ_th (mul_pos hβ hu) (mul_lt_mul_of_pos_left huv hβ)

/-- Section IV (line 316, `\cite{Simon2005}`): AWGN unfaded channel outage probability, equal to
$1$ for average SNR below the outage threshold $\gamma_{\mathrm{th}}$ and $0$ otherwise. -/
def awgnOutageProb (γ_bar γ_th : ℝ) : ℝ :=
  if γ_bar < γ_th then 1 else 0

theorem awgnOutageProb_def (γ_bar γ_th : ℝ) :
    awgnOutageProb γ_bar γ_th = if γ_bar < γ_th then 1 else 0 := by
  unfold awgnOutageProb
  rfl

@[simp]
theorem awgnOutageProb_of_lt {γ_bar γ_th : ℝ} (h : γ_bar < γ_th) :
    awgnOutageProb γ_bar γ_th = 1 :=
  ite_eq_left h

@[simp]
theorem awgnOutageProb_of_ge {γ_bar γ_th : ℝ} (h : γ_th ≤ γ_bar) :
    awgnOutageProb γ_bar γ_th = 0 :=
  ite_eq_right (not_lt.mpr h)

private theorem fasChannelMeasure_unit_port_tail_le
    {N : ℕ} {m : ℝ} {μ : ℕ → ℝ} (hm : 0 < m)
    (hμ : ∀ k ∈ Finset.Icc 2 N, (μ k) ^ 2 < 1) {c : ℝ} (hc : 0 < c) (k : Fin N) :
    (fasChannelMeasure N m (fun _ ↦ 1) μ).real
        {h : Fin N → ℂ | c ≤ |portChannelGain h k - 1|} ≤
      (1 / m) / c ^ 2 := by
  have hΩ : ∀ j ∈ Finset.Icc 2 N, (0 : ℝ) < (1 : ℝ) := fun _ _ ↦ one_pos
  have hmap := fasChannelMeasure_map_portChannelGain (N := N) hm one_pos hΩ hμ k
  have hgamma : gammaMeasure m (m / (1 : ℝ) ^ 2) = gammaScaleMeasure m (1 / m) := by
    rw [gammaScaleMeasure_def, one_pow, div_one, one_div, inv_inv]
  have hmeas_g : Measurable (fun h : Fin N → ℂ ↦ portChannelGain h k) := by
    simp_rw [portChannelGain_def]
    fun_prop
  have hset_x : MeasurableSet {x : ℝ | c ≤ |x - 1|} :=
    measurableSet_le measurable_const (by fun_prop)
  have hpre :
      (fun h : Fin N → ℂ ↦ portChannelGain h k) ⁻¹' {x : ℝ | c ≤ |x - 1|} =
        {h : Fin N → ℂ | c ≤ |portChannelGain h k - 1|} := rfl
  have hreal_eq :
      (fasChannelMeasure N m (fun _ ↦ 1) μ).real
          {h : Fin N → ℂ | c ≤ |portChannelGain h k - 1|} =
        (gammaScaleMeasure m (1 / m)).real {x : ℝ | c ≤ |x - 1|} := by
    rw [measureReal_def, ← hpre, ← Measure.map_apply hmeas_g hset_x, hmap, hgamma,
      ← measureReal_def]
  rw [hreal_eq]
  have hc_inv : 0 < 1 / m := div_pos one_pos hm
  have : IsProbabilityMeasure (gammaScaleMeasure m (1 / m)) :=
    isProbabilityMeasure_gammaScaleMeasure hm hc_inv
  have hcheb :=
    ProbabilityTheory.meas_ge_le_variance_div_sq (memLp_id_gammaScaleMeasure hm hc_inv) hc
  have hint : (gammaScaleMeasure m (1 / m))[id] = 1 := by
    change ∫ x : ℝ, x ∂gammaScaleMeasure m (1 / m) = 1
    rw [integral_id_gammaScaleMeasure hm hc_inv, mul_one_div_cancel hm.ne']
  have hvar : variance id (gammaScaleMeasure m (1 / m)) = 1 / m := by
    rw [variance_id_gammaScaleMeasure hm hc_inv]
    have hm_ne : m ≠ 0 := hm.ne'
    field_simp
  rw [hint, hvar] at hcheb
  rw [measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hcheb

/-- **Section IV (line 316, `\cite{Simon2005}`)**:
As the Nakagami fading severity parameter $m \to \infty$ (with normalized average fading power
$\Omega_k = 1$), the $N$-port correlated FAS outage probability converges to the unfaded AWGN
outage probability `awgnOutageProb γ_bar γ_th` at every threshold $\gamma_{\mathrm{th}} \ne
\overline{\gamma}$. -/
theorem tendsto_exactOutageProb_atTop_fading_eq_awgnOutageProb
    {N : ℕ} [NeZero N] {μ : ℕ → ℝ} {γ_th γ_bar : ℝ}
    (hμ : ∀ k ∈ Finset.Icc 2 N, (μ k) ^ 2 < 1)
    (hγ_th : 0 ≤ γ_th) (hγ_bar : 0 < γ_bar) (hne : γ_th ≠ γ_bar) :
    Tendsto (fun m : ℝ ↦ exactOutageProb N m (fun _ ↦ 1) μ γ_th γ_bar)
      atTop (𝓝 (awgnOutageProb γ_bar γ_th)) := by
  have hΩ : ∀ k ∈ Finset.Icc 2 N, (0 : ℝ) < (1 : ℝ) := fun _ _ ↦ one_pos
  have hfav : avgTransmitSNR γ_bar 1 = γ_bar := by simp [avgTransmitSNR_def]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [awgnOutageProb_of_ge hlt.le]
    let c : ℝ := 1 - γ_th / γ_bar
    have hc : 0 < c := sub_pos.mpr ((div_lt_one hγ_bar).mpr hlt)
    have hupper_lim : Tendsto (fun m : ℝ ↦ (1 / m) / c ^ 2) atTop (𝓝 0) := by
      have h1 : Tendsto (fun m : ℝ ↦ 1 / m) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      simpa using h1.div_const (c ^ 2)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_lim ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with m hm
      exact exactOutageProb_nonneg hm one_pos hΩ hμ hγ_th hγ_bar
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with m hm
      have := isProbabilityMeasure_fasChannelMeasure (N := N) hm (Ω := fun _ ↦ 1) one_pos μ
      rw [← hfav,
        ← fasChannelMeasure_real_outage_eq_exactOutageProb hm one_pos hΩ hμ hγ_bar one_pos hγ_th]
      have hsub :
          {h : Fin N → ℂ | fasReceivedSNR γ_bar 1 (portChannelGain h) ≤ γ_th} ⊆
            {h : Fin N → ℂ | c ≤ |portChannelGain h 0 - 1|} := by
        intro h hh
        change fasReceivedSNR γ_bar 1 (portChannelGain h) ≤ γ_th at hh
        change c ≤ |portChannelGain h 0 - 1|
        have h0 := (fasReceivedSNR_le_iff_forall_port
          (by rw [hfav]; exact hγ_bar) (portChannelGain h) γ_th).mp hh 0
        rw [abs_portChannelGain, hfav] at h0
        calc
          c = 1 - γ_th / γ_bar := rfl
          _ ≤ 1 - portChannelGain h 0 := by linarith
          _ ≤ |1 - portChannelGain h 0| := le_abs_self _
          _ = |portChannelGain h 0 - 1| := abs_sub_comm _ _
      exact (measureReal_mono hsub).trans (fasChannelMeasure_unit_port_tail_le hm hμ hc 0)
  · rw [awgnOutageProb_of_lt hgt]
    let c : ℝ := γ_th / γ_bar - 1
    have hc : 0 < c := sub_pos.mpr ((one_lt_div hγ_bar).mpr hgt)
    have hlower_lim : Tendsto (fun m : ℝ ↦ 1 - (N : ℝ) * ((1 / m) / c ^ 2)) atTop (𝓝 1) := by
      have h1 : Tendsto (fun m : ℝ ↦ (1 / m) / c ^ 2) atTop (𝓝 0) := by
        have h0 : Tendsto (fun m : ℝ ↦ 1 / m) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop tendsto_id
        simpa using h0.div_const (c ^ 2)
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_const_nhds.mul h1)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower_lim tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with m hm
      have := isProbabilityMeasure_fasChannelMeasure (N := N) hm (Ω := fun _ ↦ 1) one_pos μ
      rw [← hfav,
        ← fasChannelMeasure_real_outage_eq_exactOutageProb hm one_pos hΩ hμ hγ_bar one_pos hγ_th]
      let E : Set (Fin N → ℂ) :=
        {h : Fin N → ℂ | fasReceivedSNR γ_bar 1 (portChannelGain h) ≤ γ_th}
      let T : Fin N → Set (Fin N → ℂ) := fun k ↦
        {h : Fin N → ℂ | c ≤ |portChannelGain h k - 1|}
      have hset : E = ⋂ k : Fin N, {h : Fin N → ℂ | ‖h k‖ ^ 2 ≤ γ_th / γ_bar} := by
        ext h
        simp [E, fasReceivedSNR_le_iff_forall_port (by rw [hfav]; exact hγ_bar),
          portChannelGain_def]
      have hmeas_E : MeasurableSet E :=
        hset ▸ MeasurableSet.iInter fun k ↦ measurableSet_le (by fun_prop) measurable_const
      have hcompl :
          1 - (fasChannelMeasure N m (fun _ ↦ 1) μ).real E =
            (fasChannelMeasure N m (fun _ ↦ 1) μ).real Eᶜ := by
        rw [measureReal_compl hmeas_E]
        simp [measureReal_def]
      have hsub : Eᶜ ⊆ ⋃ k : Fin N, T k := by
        intro h hh
        change ¬ fasReceivedSNR γ_bar 1 (portChannelGain h) ≤ γ_th at hh
        rw [fasReceivedSNR_le_iff_forall_port (by rw [hfav]; exact hγ_bar), not_forall] at hh
        obtain ⟨k, hk⟩ := hh
        rw [abs_portChannelGain, hfav, not_le] at hk
        refine Set.mem_iUnion.mpr ⟨k, ?_⟩
        change c ≤ |portChannelGain h k - 1|
        calc
          c = γ_th / γ_bar - 1 := rfl
          _ ≤ portChannelGain h k - 1 := by linarith
          _ ≤ |portChannelGain h k - 1| := le_abs_self _
      have hunion :
          (fasChannelMeasure N m (fun _ ↦ 1) μ).real (⋃ k : Fin N, T k) ≤
            ∑ k : Fin N, (fasChannelMeasure N m (fun _ ↦ 1) μ).real (T k) := by
        have h1 :
            (fasChannelMeasure N m (fun _ ↦ 1) μ) (⋃ k : Fin N, T k) ≤
              ∑ k : Fin N, (fasChannelMeasure N m (fun _ ↦ 1) μ) (T k) := by
          simpa [tsum_fintype] using
            measure_iUnion_le (μ := fasChannelMeasure N m (fun _ ↦ 1) μ) T
        have h2 :
            (fasChannelMeasure N m (fun _ ↦ 1) μ).real (⋃ k : Fin N, T k) ≤
              (∑ k : Fin N, (fasChannelMeasure N m (fun _ ↦ 1) μ) (T k)).toReal :=
          ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun k _ ↦ measure_ne_top _ _) h1
        rwa [ENNReal.toReal_sum fun k _ ↦ measure_ne_top _ _] at h2
      have hsum_le :
          (∑ k : Fin N, (fasChannelMeasure N m (fun _ ↦ 1) μ).real (T k)) ≤
            (N : ℝ) * ((1 / m) / c ^ 2) := by
        calc
          ∑ k : Fin N, (fasChannelMeasure N m (fun _ ↦ 1) μ).real (T k)
            ≤ ∑ _k : Fin N, ((1 / m) / c ^ 2) :=
              Finset.sum_le_sum fun k _ ↦ fasChannelMeasure_unit_port_tail_le hm hμ hc k
          _ = (N : ℝ) * ((1 / m) / c ^ 2) := by
              rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      have hbound : 1 - (fasChannelMeasure N m (fun _ ↦ 1) μ).real E ≤
          (N : ℝ) * ((1 / m) / c ^ 2) := by
        rw [hcompl]
        exact (measureReal_mono hsub).trans (hunion.trans hsum_le)
      linarith
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with m hm
      exact exactOutageProb_le_one hm one_pos hΩ hμ hγ_th hγ_bar

/-- Section IV (lines 417–418 and Table I): Empirical sample mean
$\mathbb{E}[P] = \frac{1}{|S|} \sum_{i \in S} P_i$ over a finite evaluation grid $S$. -/
def empiricalMean {ι : Type*} (S : Finset ι) (P : ι → ℝ) : ℝ :=
  (∑ i ∈ S, P i) / (S.card : ℝ)

theorem empiricalMean_def {ι : Type*} (S : Finset ι) (P : ι → ℝ) :
    empiricalMean S P = (∑ i ∈ S, P i) / (S.card : ℝ) := by
  unfold empiricalMean
  rfl

/-- Section IV (lines 417–418 and Table I): Normalized Mean-Square Error (NMSE) goodness-of-fit
metric $\mathrm{NMSE}(S, P, \widehat{P}) =
1 - \frac{\sum_{i \in S} (P_i - \widehat{P}_i)^2}{\sum_{i \in S} (P_i - \mathbb{E}[P])^2}$
comparing the exact outage probability $P$ and the proposed approximation $\widehat{P}$ across a
finite grid $S$ of SNR/port evaluation points. -/
def nmse {ι : Type*} (S : Finset ι) (P P_hat : ι → ℝ) : ℝ :=
  1 - (∑ i ∈ S, (P i - P_hat i) ^ 2) / (∑ i ∈ S, (P i - empiricalMean S P) ^ 2)

theorem nmse_def {ι : Type*} (S : Finset ι) (P P_hat : ι → ℝ) :
    nmse S P P_hat =
      1 - (∑ i ∈ S, (P i - P_hat i) ^ 2) / (∑ i ∈ S, (P i - empiricalMean S P) ^ 2) := by
  unfold nmse
  rfl

/-- Table I caption property: $\mathrm{NMSE}(S, P, \widehat{P}) \le 1$ for every reference curve
$P$ and approximation $\widehat{P}$. -/
theorem nmse_le_one {ι : Type*} (S : Finset ι) (P P_hat : ι → ℝ) :
    nmse S P P_hat ≤ 1 := by
  unfold nmse
  have hnum : 0 ≤ ∑ i ∈ S, (P i - P_hat i) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hden : 0 ≤ ∑ i ∈ S, (P i - empiricalMean S P) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  linarith [div_nonneg hnum hden]

/-- Table I caption property: a perfect fit ($\widehat{P} = P$) achieves $\mathrm{NMSE} = 1$. -/
@[simp]
theorem nmse_self {ι : Type*} (S : Finset ι) (P : ι → ℝ) :
    nmse S P P = 1 := by
  simp [nmse]

/-- Table I caption characterization of a perfect fit: when the reference curve $P$ has positive
empirical variance on $S$, $\mathrm{NMSE}(S, P, \widehat{P}) = 1$ if and only if
$\widehat{P}_i = P_i$ at every evaluation point $i \in S$. -/
theorem nmse_eq_one_iff {ι : Type*} {S : Finset ι} {P P_hat : ι → ℝ}
    (hvar : 0 < ∑ i ∈ S, (P i - empiricalMean S P) ^ 2) :
    nmse S P P_hat = 1 ↔ ∀ i ∈ S, P_hat i = P i := by
  unfold nmse
  rw [sub_eq_self, div_eq_zero_iff, or_iff_left hvar.ne',
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  refine forall_congr' fun i ↦ imp_congr_right fun _ ↦ ?_
  rw [sq_eq_zero_iff, sub_eq_zero, eq_comm]

/-- Literal printed NMSE formula on line 417 of `MainR1.tex`
($1 - \frac{\|P - \widehat{P}\|^2}{\|P - \mathbb{E}[P]\|}$, omitting the squaring exponent on
the denominator Euclidean norm). -/
def nmseLiteralL417 {ι : Type*} (S : Finset ι) (P P_hat : ι → ℝ) : ℝ :=
  1 - (∑ i ∈ S, (P i - P_hat i) ^ 2) / Real.sqrt (∑ i ∈ S, (P i - empiricalMean S P) ^ 2)

theorem nmseLiteralL417_def {ι : Type*} (S : Finset ι) (P P_hat : ι → ℝ) :
    nmseLiteralL417 S P P_hat =
      1 - (∑ i ∈ S, (P i - P_hat i) ^ 2) / Real.sqrt (∑ i ∈ S, (P i - empiricalMean S P) ^ 2) := by
  unfold nmseLiteralL417
  rfl

/-- **Counterexample to Literal Printed NMSE Formula (`MainR1.tex`, line 417)** (recorded in
`README.md#formalization-notes`): on the non-constant $4$-point evaluation grid $P = (0, 0, 2, 2)$
and
$\widehat{P} = (1, 0, 2, 2)$, the unsquared denominator yields $\frac{1}{2} \ne \frac{3}{4}$. -/
theorem nmseLiteralL417_ne_nmse :
    let S : Finset (Fin 4) := Finset.univ
    let P : Fin 4 → ℝ := ![0, 0, 2, 2]
    let P_hat : Fin 4 → ℝ := ![1, 0, 2, 2]
    nmseLiteralL417 S P P_hat < nmse S P P_hat ∧
      nmseLiteralL417 S P P_hat ≠ nmse S P P_hat := by
  dsimp only
  have hmean : empiricalMean Finset.univ (![0, 0, 2, 2] : Fin 4 → ℝ) = 1 := by
    unfold empiricalMean
    simp [Fin.sum_univ_four]
    norm_num
  have hnum : (∑ i : Fin 4, ((![0, 0, 2, 2] : Fin 4 → ℝ) i - ![1, 0, 2, 2] i) ^ 2) = 1 := by
    simp [Fin.sum_univ_four]
  have hden :
      (∑ i : Fin 4,
        ((![0, 0, 2, 2] : Fin 4 → ℝ) i -
          empiricalMean Finset.univ (![0, 0, 2, 2] : Fin 4 → ℝ)) ^ 2) = 4 := by
    rw [hmean]
    simp [Fin.sum_univ_four]
    norm_num
  have hlit : nmseLiteralL417 Finset.univ (![0, 0, 2, 2] : Fin 4 → ℝ) ![1, 0, 2, 2] = 1 / 2 := by
    rw [nmseLiteralL417_def, hnum, hden, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq two_pos.le]
    norm_num
  have hnmse : nmse Finset.univ (![0, 0, 2, 2] : Fin 4 → ℝ) ![1, 0, 2, 2] = 3 / 4 := by
    rw [nmse_def, hnum, hden]
    norm_num
  rw [hlit, hnmse]
  exact ⟨by norm_num, by norm_num⟩

/-- Strict positivity `0 < exactOutageProb` for any valid FAS parameters and positive threshold
$\gamma_{\mathrm{th}} > 0$. -/
theorem exactOutageProb_pos
    {N : ℕ} {m : ℝ} {Ω μ : ℕ → ℝ} {γ_th γ_bar : ℝ}
    (hN : 1 ≤ N) (hm : 0 < m) (hΩ₁ : 0 < Ω 1)
    (hΩ : ∀ k ∈ Finset.Icc 2 N, 0 < Ω k)
    (hμ : ∀ k ∈ Finset.Icc 2 N, (μ k) ^ 2 < 1)
    (hγ_th : 0 < γ_th) (hγ_bar : 0 < γ_bar) :
    0 < exactOutageProb N m Ω μ γ_th γ_bar := by
  have hlow := mul_approxOutageIntegralEq9_le_exactOutageProb hm hΩ₁ hΩ hμ hγ_th.le hγ_bar
  rw [approxOutageIntegralEq9_eq_approxOutageClosedFormEq10 hN hm hΩ₁ hμ hγ_th hγ_bar] at hlow
  have hexp_pos :
      0 < ∏ k ∈ Finset.Icc 2 N,
        Real.exp (-(m * γ_th / ((Ω k) ^ 2 * (1 - (μ k) ^ 2) * γ_bar))) :=
    Finset.prod_pos fun _ _ ↦ Real.exp_pos _
  have hx : 0 < γ_th / γ_bar := div_pos hγ_th hγ_bar
  have hrat :=
    approxOutageClosedFormEq10_eq_fasAsymptoticCDF_mul_ratio hN hm hΩ₁ hΩ hμ hx hγ_bar
  rw [div_mul_cancel₀ _ hγ_bar.ne'] at hrat
  have hC : 0 < m * corrSumFactor N μ / (Ω 1) ^ 2 * (γ_th / γ_bar) :=
    mul_pos (div_pos (mul_pos hm (corrSumFactor_pos hμ)) (sq_pos_of_pos hΩ₁)) hx
  have hEq10_pos : 0 < approxOutageClosedFormEq10 N m Ω μ γ_th γ_bar := by
    rw [hrat]
    exact mul_pos (fasAsymptoticCDF_pos hm hΩ₁ hΩ hμ hx)
      (div_pos (lowerIncompleteGamma_pos hm hC) (div_pos (Real.rpow_pos_of_pos hC m) hm))
  exact (mul_pos hexp_pos hEq10_pos).trans_le hlow

/-- Strict upper bound `exactOutageProb < 1` for every valid FAS configuration. -/
theorem exactOutageProb_lt_one
    {N : ℕ} {m : ℝ} {Ω μ : ℕ → ℝ} {γ_th γ_bar : ℝ}
    (hm : 0 < m) (hΩ₁ : 0 < Ω 1) (hγ_th : 0 ≤ γ_th) (hγ_bar : 0 < γ_bar) :
    exactOutageProb N m Ω μ γ_th γ_bar < 1 := by
  have hpref : 0 ≤ 2 * m ^ m / (Real.Gamma m * (Ω 1) ^ (2 * m)) := by
    have hG : 0 < Real.Gamma m := Real.Gamma_pos_of_pos hm
    have hΩ : 0 < (Ω 1) ^ (2 * m) := Real.rpow_pos_of_pos hΩ₁ (2 * m)
    have hpow : 0 < m ^ m := Real.rpow_pos_of_pos hm m
    positivity
  have hle_one : exactOutageProb N m Ω μ γ_th γ_bar ≤ exactOutageProb 1 m Ω μ γ_th γ_bar := by
    rw [exactOutageProb_def, exactOutageProb_def]
    refine mul_le_mul_of_nonneg_left ?_ hpref
    have hR : 0 ≤ Real.sqrt (γ_th / γ_bar) := Real.sqrt_nonneg _
    have hintN := intervalIntegrable_exactOutageProb_integrand N hm Ω μ γ_th γ_bar _ hR
    have hint1 := intervalIntegrable_exactOutageProb_integrand 1 hm Ω μ γ_th γ_bar _ hR
    refine intervalIntegral.integral_mono_on hR hintN hint1 fun r₁ hr₁ ↦ ?_
    have hIcc1 : Finset.Icc 2 1 = ∅ := by rfl
    rw [hIcc1, Finset.prod_empty, mul_one]
    refine mul_le_of_le_one_right
      (mul_nonneg (Real.rpow_nonneg hr₁.1 _) (Real.exp_pos _).le) ?_
    exact Finset.prod_le_one₀ (fun _ _ ↦ one_sub_marcumQ_nonneg hm.le _ _)
      (fun _ _ ↦ one_sub_marcumQ_le_one hm.le _ _)
  rw [exactOutageProb_one_port hm hΩ₁ hγ_th hγ_bar] at hle_one
  exact hle_one.trans_lt (TauCeti.regularizedGamma_lt_one _ _)

/-- **Intended-Domain Multi-Port Joint Non-Vacuity Check (Figure 1 Spatial Parameters)**:
On the genuinely correlated $2$-port Nakagami-$m$ FAS specialization using Section IV Figure 1's
spatial parameters ($W = 0.3$, $m = 1$, $\Omega_k = 1$; Figure 1 plots $N \in \{10, 100, 300\}$
and $\gamma_{\mathrm{th}} = 1\text{ dB}$), evaluated at $N = 2$,
$\mu_k = \mu(2, 0.3)$ from Equation (5), $\gamma_{\mathrm{th}} = 1$, and $\overline{\gamma} = 1$,
the spatial correlation satisfies $0 < \mu^2 < 1$ strictly, the joint correlated channel measure
`fasChannelMeasure` is a probability measure, both the exact outage probability Equation (4) and
Proposition 1's approximation Equation (6) lie strictly in $(0, 1)$, and $G_d = 2$. -/
theorem intendedDomain_twoPort_correlated_nonvacuity :
    let W : ℝ := 3 / 10
    let Ω : ℕ → ℝ := fun _ ↦ 1
    let μ : ℕ → ℝ := fun _ ↦ spatialCorrelation 2 W
    (∀ k ∈ Finset.Icc 1 2, 0 < Ω k) ∧
      (∀ k ∈ Finset.Icc 2 2, 0 < (μ k) ^ 2 ∧ (μ k) ^ 2 < 1) ∧
      IsProbabilityMeasure (fasChannelMeasure 2 1 Ω μ) ∧
      0 < asymptoticCoeffA0 2 1 Ω μ ∧
      0 < gammaScaleBeta 2 1 Ω μ ∧
      0 < exactOutageProb 2 1 Ω μ 1 1 ∧
      exactOutageProb 2 1 Ω μ 1 1 < 1 ∧
      0 < outageProbApprox 2 1 Ω μ 1 1 ∧
      outageProbApprox 2 1 Ω μ 1 1 < 1 ∧
      diversityOrder 2 1 = 2 := by
  dsimp only
  have hfig := zero_lt_spatialCorrelationSq_two_fig1
  have hΩ : ∀ k ∈ Finset.Icc 1 2, (0 : ℝ) < 1 := fun _ _ ↦ one_pos
  have hΩ2 : ∀ k ∈ Finset.Icc 2 2, (0 : ℝ) < 1 := fun _ _ ↦ one_pos
  have hμ_strict : ∀ k ∈ Finset.Icc 2 2,
      0 < spatialCorrelation 2 (3 / 10) ^ 2 ∧ spatialCorrelation 2 (3 / 10) ^ 2 < 1 := by
    intro _ _
    rw [sq_spatialCorrelation]
    exact hfig
  have hμ : ∀ k ∈ Finset.Icc 2 2, spatialCorrelation 2 (3 / 10) ^ 2 < 1 := fun k hk ↦
    (hμ_strict k hk).2
  have hN : 1 ≤ 2 := by decide
  have hprob : IsProbabilityMeasure
      (fasChannelMeasure 2 1 (fun _ ↦ 1) (fun _ ↦ spatialCorrelation 2 (3 / 10))) :=
    isProbabilityMeasure_fasChannelMeasure (N := 2) one_pos one_pos _
  have ha₀ : 0 < asymptoticCoeffA0 2 1 (fun _ ↦ 1)
      (fun _ ↦ spatialCorrelation 2 (3 / 10)) :=
    asymptoticCoeffA0_pos one_pos one_pos hΩ2 hμ
  have hβ : 0 < gammaScaleBeta 2 1 (fun _ ↦ 1)
      (fun _ ↦ spatialCorrelation 2 (3 / 10)) :=
    gammaScaleBeta_pos hN one_pos one_pos hΩ2 hμ
  have hα : 0 < gammaShapeAlpha 2 1 := gammaShapeAlpha_pos hN one_pos
  refine ⟨hΩ, hμ_strict, hprob, ha₀, hβ,
    exactOutageProb_pos hN one_pos one_pos hΩ2 hμ one_pos one_pos,
    exactOutageProb_lt_one one_pos one_pos zero_le_one one_pos, ?_, ?_, ?_⟩
  · rw [outageProbApprox_eq_regularizedGamma]
    exact TauCeti.regularizedGamma_pos hα (div_pos one_pos (mul_pos hβ one_pos))
  · rw [outageProbApprox_eq_regularizedGamma]
    exact TauCeti.regularizedGamma_lt_one _ _
  · unfold diversityOrder
    norm_num

end Papers.arxiv_2309_08423
