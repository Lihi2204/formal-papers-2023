module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacek Miękisz, Javad Mohamadichamgavi,
   Raffi Vardanyan, "Small time delay approximation in replicator dynamics", arXiv:2303.08200
   (v1), https://arxiv.org/abs/2303.08200v1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_08200.SmallDelayApprox

import Mathlib.Tactic.Positivity

/-!
# Snowdrift Game with Strategy-Dependent Small Time Delays

This module formalizes Subsection 4.1 (`\label{sec:4}`, Snowdrift game) of Jacek Miękisz,
Javad Mohamadichamgavi, and Raffi Vardanyan,
*"Small time delay approximation in replicator dynamics"* (`arXiv:2303.08200v1`):

- **Payoff matrix and general parameters ($b > c$)**: `snowdriftMatrix b c` with $a = b - c/2$,
  $b_{CD} = b - c$, $c_{DC} = b$, $d = 0$, standing interior-Nash condition `0 < c < b`,
  verification of `alphaCoeff`, `betaCoeff`, and `gammaCoeff`, and delay-free unique ESS at
  $\bar{x}_0 = (b - c) / (b - c/2)$.
- **Benchmark case $b = 6, c = 4$ (Equation 15)**:
  explicit coefficients $\alpha = 12(\tau_D - \tau_C)$,
  $\beta = 6\tau_D - 10\tau_C - 4$, $\gamma = 2\tau_C + 2$, exact match with Equation (15),
  and rationalized root formula $\bar{x}(\tau_C, \tau_D)$ covering both $\tau_D \ne \tau_C$
  and the diagonal $\tau_D = \tau_C$ where $\bar{x} = 1/2$.
- **Critical threshold $\tau_D^* = (10\tau_C + 1)/9$ and stability/monotonicity**:
  - `snowdriftStationary64` $\in (0, 1)$ for $0 \le \tau_C$ and $0 \le \tau_D < (10\tau_C + 1)/9$
    (including $\tau_D^* = 1/9$ when $\tau_C = 0$).
  - Continuity on $\{(\tau_C, \tau_D) \mid 0 \le \tau_C, \tau_D \le (10\tau_C + 1)/9\}$ and
    uniqueness of the stationary root in $[0, 1]$.
  - Strict monotonicity: decreasing in $\tau_C$ and increasing in $\tau_D$ (bigger delay of a
    strategy yields smaller stationary proportion).
  - Exact diagonal slices corresponding to Figure 1 (`\label{fig1}`, `sd.PDF`):
    (a) $\tau_D = 0$, (b) $\tau_C = 0$ ($\tau_D^* = 1/9$), (c) $\tau_D = 2\tau, \tau_C = \tau$
    ($\tau^* = 1/8 = 0.125$, rounded as $0.12$ in Figure 1(c)), and
    (d) $\tau_C = 2\tau, \tau_D = \tau$ (strictly decreasing in $\tau$).
  - Phase-line drift of the reduced ODE (12): on $(0, 1)$, `smallDelayRHS` is unconditionally
    positive below $\bar{x}$ and negative above $\bar{x}$ when $\tau_D < \tau_D^*(\tau_C)$ (so
    $\bar{x}$ is the attracting interior equilibrium on $(0, 1)$), and strictly positive on all
    of $(0, 1)$ when $\tau_D \ge \tau_D^*(\tau_C)$ with $\tau_C \ge 0$ (pushing every interior
    state toward $x = 1$).

## Main declarations

- `Papers.arxiv_2303_08200.snowdriftMatrix`: Snowdrift payoff matrix $U_1$.
- `Papers.arxiv_2303_08200.snowdrift_alphaCoeff`,
  `Papers.arxiv_2303_08200.snowdrift_betaCoeff`,
  `Papers.arxiv_2303_08200.snowdrift_gammaCoeff`: general coefficients for $U_1$.
- `Papers.arxiv_2303_08200.snowdriftStationary64`,
  `Papers.arxiv_2303_08200.snowdriftThreshold`: Equation (15) rationalized root and threshold
  $\tau_D^* = (10\tau_C + 1)/9$.
- `Papers.arxiv_2303_08200.snowdriftStationary64_eq_paper_formula`,
  `Papers.arxiv_2303_08200.snowdriftStationary64_mem_Ioo`,
  `Papers.arxiv_2303_08200.continuousOn_snowdriftStationary64`,
  `Papers.arxiv_2303_08200.snowdriftStationary64_strictAnti_tauC`,
  `Papers.arxiv_2303_08200.snowdriftStationary64_strictMono_tauD`,
  `Papers.arxiv_2303_08200.snowdrift64_smallDelayK_pos`,
  `Papers.arxiv_2303_08200.smallDelayRHS_snowdrift64_pos_of_ge_threshold`: full analytic
  analysis of the $(b = 6, c = 4)$ Snowdrift game.

## Source correspondence

- `smalldelaysBioPhysMath.tex` lines 232–277 (`\label{sec:4}`, `sd.PDF`).

## Formalization Notes

None (note: Figure 1(c) plots the threshold $\tau^* = 1/8 = 0.125$ rounded to two decimal places
as $\tau^* = 0.12$).
-/

@[expose] public section

namespace Papers.arxiv_2303_08200

/-! ### General Snowdrift Game ($b > c$) -/

/-- Payoff matrix $U_1 = \begin{pmatrix} b - c/2 & b - c \\ b & 0 \end{pmatrix}$ for the
Snowdrift game (Subsection 4.1). -/
noncomputable def snowdriftMatrix (b c : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  payoffMatrix (b - c / 2) (b - c) b 0

/-- Definitional unfolding of `snowdriftMatrix`. -/
theorem snowdriftMatrix_def (b c : ℝ) :
    snowdriftMatrix b c = payoffMatrix (b - c / 2) (b - c) b 0 := rfl

/-- Under $0 < c$ and $c < b$, the Snowdrift game satisfies `HasUniqueInteriorNash`
(anti-coordination branch: $b - c/2 < b$ and $0 < b - c$). -/
theorem hasUniqueInteriorNash_snowdrift {b c : ℝ} (hc : 0 < c) (hbc : c < b) :
    HasUniqueInteriorNash (b - c / 2) (b - c) b 0 :=
  Or.inl ⟨by linarith, by linarith⟩

/-- In the delay-free Snowdrift game ($0 < c < b$), the interior stationary state
$(b - c)/(b - c/2)$ is evolutionarily stable on `GameTheory.simplexSet (Fin 2)`. -/
theorem isEvolutionarilyStableOn_snowdrift {b c : ℝ} (hc : 0 < c) (hbc : c < b) :
    GameTheory.IsEvolutionarilyStableOn (GameTheory.simplexSet (Fin 2))
      (fun y z ↦ dotProduct y ((snowdriftMatrix b c).mulVec z))
      ![(b - c) / (b - c / 2), 1 - (b - c) / (b - c / 2)] := by
  have h0 : noDelayInteriorEquilibrium (b - c / 2) (b - c) b 0 = (b - c) / (b - c / 2) := by
    rw [noDelayInteriorEquilibrium_def]
    ring_nf
  rw [← h0, snowdriftMatrix_def]
  exact isEvolutionarilyStableOn_noDelayInteriorEquilibrium (by linarith) (by linarith)

/-- Coefficient $\alpha = (\tau_D - \tau_C) b c / 2$ for the general Snowdrift game. -/
theorem snowdrift_alphaCoeff (b c τC τD : ℝ) :
    alphaCoeff (b - c / 2) (b - c) b 0 τC τD = (τD - τC) * b * c / 2 := by
  rw [alphaCoeff_def]
  ring

/-- Coefficient $\beta = \tau_D b (b - c - 1) - \tau_C (b (b - c) - c / 2) + c / 2 - b$
for the general Snowdrift game. -/
theorem snowdrift_betaCoeff (b c τC τD : ℝ) :
    betaCoeff (b - c / 2) (b - c) b 0 τC τD =
      τD * b * (b - c - 1) - τC * (b * (b - c) - c / 2) + c / 2 - b := by
  rw [betaCoeff_def]
  ring

/-- Coefficient $\gamma = \tau_C (b - c) + b - c$ for the general Snowdrift game. -/
theorem snowdrift_gammaCoeff (b c τC τD : ℝ) :
    gammaCoeff (b - c) 0 τC τD = τC * (b - c) + b - c := by
  rw [gammaCoeff_def]
  ring

/-! ### Benchmark Parameters $b = 6, c = 4$ (Equation 15 and Threshold $\tau_D^*$) -/

/-- Critical defection-delay threshold $\tau_D^*(\tau_C) = \frac{10 \tau_C + 1}{9}$ for the
Snowdrift game with $b = 6, c = 4$ (Section 4.1, line 276). -/
noncomputable def snowdriftThreshold (τC : ℝ) : ℝ :=
  (10 * τC + 1) / 9

/-- Definitional unfolding of `snowdriftThreshold`. -/
theorem snowdriftThreshold_def (τC : ℝ) :
    snowdriftThreshold τC = (10 * τC + 1) / 9 := rfl

@[simp]
theorem snowdriftThreshold_zero : snowdriftThreshold 0 = 1 / 9 := by
  rw [snowdriftThreshold_def]
  norm_num

/-- For $b = 6, c = 4$, `alphaCoeff` equals $12 (\tau_D - \tau_C)$. -/
theorem snowdrift64_alphaCoeff (τC τD : ℝ) :
    alphaCoeff (6 - 4 / 2) (6 - 4) 6 0 τC τD = 12 * (τD - τC) := by
  rw [snowdrift_alphaCoeff]
  ring

/-- For $b = 6, c = 4$, `betaCoeff` equals $6\tau_D - 10\tau_C - 4$. -/
theorem snowdrift64_betaCoeff (τC τD : ℝ) :
    betaCoeff (6 - 4 / 2) (6 - 4) 6 0 τC τD = 6 * τD - 10 * τC - 4 := by
  rw [snowdrift_betaCoeff]
  ring

/-- For $b = 6, c = 4$, `gammaCoeff` equals $2\tau_C + 2$. -/
theorem snowdrift64_gammaCoeff (τC τD : ℝ) :
    gammaCoeff (6 - 4) 0 τC τD = 2 * τC + 2 := by
  rw [snowdrift_gammaCoeff]
  ring

/-- Discriminant for $b = 6, c = 4$:
$\Delta_{6,4} = (6\tau_D - 10\tau_C - 4)^2 - 48 (\tau_D - \tau_C)(2\tau_C + 2)$. -/
noncomputable def snowdriftDisc64 (τC τD : ℝ) : ℝ :=
  (6 * τD - 10 * τC - 4) ^ 2 - 48 * (τD - τC) * (2 * τC + 2)

/-- Definitional unfolding of `snowdriftDisc64`. -/
theorem snowdriftDisc64_def (τC τD : ℝ) :
    snowdriftDisc64 τC τD =
      (6 * τD - 10 * τC - 4) ^ 2 - 48 * (τD - τC) * (2 * τC + 2) := rfl

/-- Discriminant formula $\Delta_{6,4}$ equals the general `discriminant` at $b = 6, c = 4$. -/
theorem snowdrift64_discriminant (τC τD : ℝ) :
    discriminant (6 - 4 / 2) (6 - 4) 6 0 τC τD = snowdriftDisc64 τC τD := by
  rw [discriminant_def, snowdrift64_alphaCoeff, snowdrift64_betaCoeff, snowdrift64_gammaCoeff,
    snowdriftDisc64_def]
  ring

/-- Completed-square form of `snowdriftDisc64`. -/
theorem snowdriftDisc64_eq (τC τD : ℝ) :
    snowdriftDisc64 τC τD = 36 * (3 * τC + 2 - τD) ^ 2 - 128 * (τC + 1) ^ 2 := by
  rw [snowdriftDisc64_def]
  ring

/-- For all $\tau_C \ge 0$ and $\tau_D \le \tau_D^*(\tau_C)$, the Snowdrift discriminant
satisfies $\Delta_{6,4} \ge \frac{4}{9}(\tau_C + 1)^2$. -/
theorem snowdrift64_disc_ge_of_le_threshold {τC τD : ℝ} (hτC : 0 ≤ τC)
    (hτD : τD ≤ snowdriftThreshold τC) :
    4 / 9 * (τC + 1) ^ 2 ≤ snowdriftDisc64 τC τD := by
  rw [snowdriftThreshold_def] at hτD
  rw [snowdriftDisc64_eq]
  have hdiff : 17 * τC / 9 + 17 / 9 ≤ 3 * τC + 2 - τD := by linarith
  have hsq : (17 * τC / 9 + 17 / 9) ^ 2 ≤ (3 * τC + 2 - τD) ^ 2 :=
    sq_le_sq' (by linarith) hdiff
  calc
    4 / 9 * (τC + 1) ^ 2 = 36 * (17 * τC / 9 + 17 / 9) ^ 2 - 128 * (τC + 1) ^ 2 := by ring
    _ ≤ 36 * (3 * τC + 2 - τD) ^ 2 - 128 * (τC + 1) ^ 2 := by linarith

/-- Strict positivity of `snowdriftDisc64` for $\tau_C \ge 0$ and $\tau_D \le \tau_D^*(\tau_C)$. -/
theorem snowdrift64_disc_pos_of_le_threshold {τC τD : ℝ} (hτC : 0 ≤ τC)
    (hτD : τD ≤ snowdriftThreshold τC) :
    0 < snowdriftDisc64 τC τD := by
  have h1 := snowdrift64_disc_ge_of_le_threshold hτC hτD
  have h2 : 0 < 4 / 9 * (τC + 1) ^ 2 := by positivity
  linarith

/-- Strict positivity of $-\beta = 10\tau_C + 4 - 6\tau_D$ for $\tau_C \ge 0$ and
$\tau_D \le \tau_D^*(\tau_C)$. -/
theorem snowdrift64_negBeta_pos_of_le_threshold {τC τD : ℝ} (hτC : 0 ≤ τC)
    (hτD : τD ≤ snowdriftThreshold τC) :
    0 < 10 * τC + 4 - 6 * τD := by
  rw [snowdriftThreshold_def] at hτD
  linarith

/-- Rationalized expression for the Snowdrift stationary state $\bar{x}(\tau_C, \tau_D)$ at
$b = 6, c = 4$:
$$\bar{x}(\tau_C, \tau_D) = \frac{4\tau_C + 4}{10\tau_C + 4 - 6\tau_D +
\sqrt{\Delta_{6,4}(\tau_C, \tau_D)}}.$$
This agrees identically with Equation (15) for $\tau_D \ne \tau_C$ and extends smoothly across
the equal-delay diagonal $\tau_D = \tau_C$ with $\bar{x}(\tau, \tau) = 1/2$. -/
noncomputable def snowdriftStationary64 (τC τD : ℝ) : ℝ :=
  (4 * τC + 4) / (10 * τC + 4 - 6 * τD + Real.sqrt (snowdriftDisc64 τC τD))

/-- Definitional unfolding of `snowdriftStationary64`. -/
theorem snowdriftStationary64_def (τC τD : ℝ) :
    snowdriftStationary64 τC τD =
      (4 * τC + 4) / (10 * τC + 4 - 6 * τD + Real.sqrt (snowdriftDisc64 τC τD)) := rfl

/-- The denominator of `snowdriftStationary64` is strictly positive whenever $\tau_C \ge 0$ and
$\tau_D \le \tau_D^*(\tau_C)$. -/
theorem snowdriftStationary64_denom_pos {τC τD : ℝ} (hτC : 0 ≤ τC)
    (hτD : τD ≤ snowdriftThreshold τC) :
    0 < 10 * τC + 4 - 6 * τD + Real.sqrt (snowdriftDisc64 τC τD) := by
  have hb := snowdrift64_negBeta_pos_of_le_threshold hτC hτD
  have hs := Real.sqrt_nonneg (snowdriftDisc64 τC τD)
  linarith

/-- **Agreement with Equation (15)**: whenever $\tau_C \ge 0$,
$\tau_D \le \tau_D^*(\tau_C)$, and $\tau_D \ne \tau_C$, `snowdriftStationary64` equals the paper's
Equation (15) formula. -/
theorem snowdriftStationary64_eq_paper_formula {τC τD : ℝ} (hτC : 0 ≤ τC)
    (hτD : τD ≤ snowdriftThreshold τC) (hne : τD ≠ τC) :
    snowdriftStationary64 τC τD =
      (-(6 * τD - 10 * τC - 4) -
        Real.sqrt ((6 * τD - 10 * τC - 4) ^ 2 - 48 * (τD - τC) * (2 * τC + 2))) /
        (24 * (τD - τC)) := by
  have hα : alphaCoeff (6 - 4 / 2) (6 - 4) 6 0 τC τD ≠ 0 := by
    rw [snowdrift64_alphaCoeff]
    exact mul_ne_zero (by norm_num) (sub_ne_zero.mpr hne)
  have hΔ : 0 ≤ discriminant (6 - 4 / 2) (6 - 4) 6 0 τC τD := by
    rw [snowdrift64_discriminant]
    exact le_of_lt (snowdrift64_disc_pos_of_le_threshold hτC hτD)
  have hden_pos := snowdriftStationary64_denom_pos hτC hτD
  have hden : -betaCoeff (6 - 4 / 2) (6 - 4) 6 0 τC τD +
      Real.sqrt (discriminant (6 - 4 / 2) (6 - 4) 6 0 τC τD) ≠ 0 := by
    rw [snowdrift64_betaCoeff, snowdrift64_discriminant]
    linarith
  have hrat := stationaryRootMinus_eq_rationalized hα hΔ hden
  rw [stationaryRootMinus_def, snowdrift64_alphaCoeff, snowdrift64_betaCoeff,
    snowdrift64_gammaCoeff, snowdrift64_discriminant, snowdriftDisc64_def] at hrat
  have h1 : snowdriftStationary64 τC τD =
      2 * (2 * τC + 2) /
        (-(6 * τD - 10 * τC - 4) +
          Real.sqrt ((6 * τD - 10 * τC - 4) ^ 2 - 48 * (τD - τC) * (2 * τC + 2))) := by
    rw [snowdriftStationary64_def, snowdriftDisc64_def]
    ring_nf
  rw [h1, ← hrat]
  ring_nf

/-- Value along the equal-delay diagonal $\tau_D = \tau_C \ge 0$: $\bar{x}(\tau, \tau) = 1/2$. -/
theorem snowdriftStationary64_self {τ : ℝ} (hτ : 0 ≤ τ) :
    snowdriftStationary64 τ τ = 1 / 2 := by
  rw [snowdriftStationary64_def, snowdriftDisc64_def]
  have hsq : (6 * τ - 10 * τ - 4) ^ 2 - 48 * (τ - τ) * (2 * τ + 2) = (4 * τ + 4) ^ 2 := by ring
  rw [hsq, Real.sqrt_sq (by linarith)]
  have hpos : 4 * τ + 4 ≠ 0 := by linarith
  have hden : 10 * τ + 4 - 6 * τ + (4 * τ + 4) = (4 * τ + 4) * 2 := by ring
  rw [hden, ← div_div, div_self hpos]

/-- Value at the threshold $\tau_D = \tau_D^*(\tau_C) = (10\tau_C + 1)/9$: $\bar{x} = 1$. -/
theorem snowdriftStationary64_at_threshold {τC : ℝ} (hτC : 0 ≤ τC) :
    snowdriftStationary64 τC (snowdriftThreshold τC) = 1 := by
  rw [snowdriftStationary64_def, snowdriftThreshold_def, snowdriftDisc64_def]
  have hlin : 10 * τC + 4 - 6 * ((10 * τC + 1) / 9) = 10 * (τC + 1) / 3 := by ring
  have hsq : (6 * ((10 * τC + 1) / 9) - 10 * τC - 4) ^ 2 -
      48 * ((10 * τC + 1) / 9 - τC) * (2 * τC + 2) = (2 * (τC + 1) / 3) ^ 2 := by ring
  rw [hsq, Real.sqrt_sq (by linarith), hlin]
  have hpos : 4 * τC + 4 ≠ 0 := by linarith
  field_simp [hpos]
  ring

/-- `snowdriftStationary64 τC τD` solves the stationary quadratic (13) for $b = 6, c = 4$. -/
theorem stationaryQuadratic_snowdrift64 {τC τD : ℝ} (hτC : 0 ≤ τC)
    (hτD : τD ≤ snowdriftThreshold τC) :
    stationaryQuadratic (6 - 4 / 2) (6 - 4) 6 0 τC τD
      (snowdriftStationary64 τC τD) = 0 := by
  by_cases heq : τD = τC
  · subst heq
    rw [snowdriftStationary64_self hτC, stationaryQuadratic_equalDelays]
    ring
  · have hα : alphaCoeff (6 - 4 / 2) (6 - 4) 6 0 τC τD ≠ 0 := by
      rw [snowdrift64_alphaCoeff]
      exact mul_ne_zero (by norm_num) (sub_ne_zero.mpr heq)
    have hΔ : 0 ≤ discriminant (6 - 4 / 2) (6 - 4) 6 0 τC τD := by
      rw [snowdrift64_discriminant]
      exact le_of_lt (snowdrift64_disc_pos_of_le_threshold hτC hτD)
    have hroot : snowdriftStationary64 τC τD =
        stationaryRootMinus (6 - 4 / 2) (6 - 4) 6 0 τC τD := by
      rw [snowdriftStationary64_eq_paper_formula hτC hτD heq, stationaryRootMinus_def,
        snowdrift64_alphaCoeff, snowdrift64_betaCoeff, snowdrift64_discriminant,
        snowdriftDisc64_def]
      ring_nf
    rw [hroot]
    exact (stationaryQuadratic_eq_zero_iff_root hα hΔ).mpr (Or.inr rfl)

/-- On the sub-threshold region $\tau_C \ge 0$, $\tau_D < \tau_D^*(\tau_C)$,
`snowdriftStationary64 τC τD` lies strictly in $(0, 1)$. -/
theorem snowdriftStationary64_mem_Ioo {τC τD : ℝ} (hτC : 0 ≤ τC)
    (hτD : τD < snowdriftThreshold τC) :
    snowdriftStationary64 τC τD ∈ Set.Ioo (0 : ℝ) 1 := by
  have hle : τD ≤ snowdriftThreshold τC := le_of_lt hτD
  have hden := snowdriftStationary64_denom_pos hτC hle
  rw [Set.mem_Ioo, snowdriftStationary64_def]
  constructor
  · exact div_pos (by linarith) hden
  · rw [div_lt_one hden]
    have hdiff : (6 * τD - 6 * τC) ^ 2 < snowdriftDisc64 τC τD := by
      rw [snowdriftThreshold_def] at hτD
      have hid : snowdriftDisc64 τC τD - (6 * τD - 6 * τC) ^ 2 =
          16 * (τC + 1) * (10 * τC + 1 - 9 * τD) := by
        rw [snowdriftDisc64_def]
        ring
      have hpos : 0 < 16 * (τC + 1) * (10 * τC + 1 - 9 * τD) :=
        mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith)
      linarith
    have hlt_sqrt : 6 * τD - 6 * τC < Real.sqrt (snowdriftDisc64 τC τD) :=
      Real.lt_sqrt_of_sq_lt hdiff
    linarith

/-- Uniqueness in $[0, 1]$: for $\tau_C \ge 0$ and $\tau_D < \tau_D^*(\tau_C)$, the only
root of `stationaryQuadratic` in $[0, 1]$ is `snowdriftStationary64 τC τD`. -/
theorem snowdrift64_stationaryQuadratic_unique_in_Icc {τC τD x : ℝ} (hτC : 0 ≤ τC)
    (hτD : τD < snowdriftThreshold τC) (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hq : stationaryQuadratic (6 - 4 / 2) (6 - 4) 6 0 τC τD x = 0) :
    x = snowdriftStationary64 τC τD := by
  by_cases heq : τD = τC
  · subst heq
    have hq' := (stationaryQuadratic_equalDelays_iff (hasUniqueInteriorNash_snowdrift
      (by norm_num) (by norm_num)) (by linarith)).mp hq
    rw [hq', noDelayInteriorEquilibrium_def, snowdriftStationary64_self hτC]
    norm_num
  · have hα : alphaCoeff (6 - 4 / 2) (6 - 4) 6 0 τC τD ≠ 0 := by
      rw [snowdrift64_alphaCoeff]
      exact mul_ne_zero (by norm_num) (sub_ne_zero.mpr heq)
    have hΔ : 0 ≤ discriminant (6 - 4 / 2) (6 - 4) 6 0 τC τD := by
      rw [snowdrift64_discriminant]
      exact le_of_lt (snowdrift64_disc_pos_of_le_threshold hτC (le_of_lt hτD))
    have hroots := (stationaryQuadratic_eq_zero_iff_root hα hΔ).mp hq
    rcases hroots with hp | hm
    · exfalso
      rw [hp, stationaryRootPlus_def, snowdrift64_alphaCoeff, snowdrift64_betaCoeff,
        snowdrift64_discriminant] at hx
      rcases lt_or_gt_of_ne heq with hlt | hgt
      · have hsq_lt : (-(6 * τD - 10 * τC - 4)) ^ 2 < snowdriftDisc64 τC τD := by
          rw [snowdriftDisc64_def]
          have hneg : 48 * (τD - τC) * (2 * τC + 2) < 0 :=
            mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) (by linarith)) (by linarith)
          linarith
        have hsqrt_gt : -(6 * τD - 10 * τC - 4) < Real.sqrt (snowdriftDisc64 τC τD) :=
          Real.lt_sqrt_of_sq_lt hsq_lt
        have hb := snowdrift64_negBeta_pos_of_le_threshold hτC (le_of_lt hτD)
        have hnum_pos : 0 < -(6 * τD - 10 * τC - 4) + Real.sqrt (snowdriftDisc64 τC τD) := by
          linarith
        have hden_neg : 2 * (12 * (τD - τC)) < 0 := by linarith
        have hneg_root : (-(6 * τD - 10 * τC - 4) + Real.sqrt (snowdriftDisc64 τC τD)) /
            (2 * (12 * (τD - τC))) < 0 := div_neg_of_pos_of_neg hnum_pos hden_neg
        linarith [hx.1]
      · have hid : snowdriftDisc64 τC τD - (6 * τD - 6 * τC) ^ 2 =
            16 * (τC + 1) * (10 * τC + 1 - 9 * τD) := by
          rw [snowdriftDisc64_def]; ring
        rw [snowdriftThreshold_def] at hτD
        have hpos : 0 < 16 * (τC + 1) * (10 * τC + 1 - 9 * τD) :=
          mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith)
        have hsqrt_gt : 6 * τD - 6 * τC < Real.sqrt (snowdriftDisc64 τC τD) :=
          Real.lt_sqrt_of_sq_lt (by linarith)
        have hnum_gt : 2 * (12 * (τD - τC)) <
            -(6 * τD - 10 * τC - 4) + Real.sqrt (snowdriftDisc64 τC τD) := by
          linarith
        have hden_pos : 0 < 2 * (12 * (τD - τC)) := by linarith
        have hgt_one : 1 < (-(6 * τD - 10 * τC - 4) + Real.sqrt (snowdriftDisc64 τC τD)) /
            (2 * (12 * (τD - τC))) := (one_lt_div hden_pos).mpr hnum_gt
        linarith [hx.2]
    · rw [hm, snowdriftStationary64_eq_paper_formula hτC (le_of_lt hτD) heq,
        stationaryRootMinus_def, snowdrift64_alphaCoeff, snowdrift64_betaCoeff,
        snowdrift64_discriminant, snowdriftDisc64_def]
      ring_nf

/-- **Continuous dependence on $(\tau_C, \tau_D)$**: `snowdriftStationary64` is continuous on the
sub-threshold region $\{(\tau_C, \tau_D) \mid 0 \le \tau_C \land \tau_D \le \tau_D^*(\tau_C)\}$,
including across the equal-delay diagonal $\tau_C = \tau_D$. -/
theorem continuousOn_snowdriftStationary64 :
    ContinuousOn (fun p : ℝ × ℝ ↦ snowdriftStationary64 p.1 p.2)
      {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.2 ≤ snowdriftThreshold p.1} := by
  intro p hp
  have hden := snowdriftStationary64_denom_pos hp.1 hp.2
  refine ContinuousAt.continuousWithinAt ?_
  unfold snowdriftStationary64 snowdriftDisc64
  refine ContinuousAt.div ?_ ?_ (ne_of_gt hden)
  · fun_prop
  · fun_prop

/-! ### Sign of `stationaryQuadratic` and Monotonicity / Phase-Line Flow (Section 4.1) -/

private lemma snowdrift64_quadratic_root_sign {τC τD x : ℝ} (hτC : 0 ≤ τC)
    (hτD : τD ≤ snowdriftThreshold τC) (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hq_neg : stationaryQuadratic (6 - 4 / 2) (6 - 4) 6 0 τC τD x < 0) :
    snowdriftStationary64 τC τD < x := by
  have hx0_pos : 0 < stationaryQuadratic (6 - 4 / 2) (6 - 4) 6 0 τC τD 0 := by
    rw [stationaryQuadratic_def, snowdrift64_alphaCoeff, snowdrift64_betaCoeff,
      snowdrift64_gammaCoeff]
    linarith
  by_contra hle
  push Not at hle
  have hcont : ContinuousOn (stationaryQuadratic (6 - 4 / 2) (6 - 4) 6 0 τC τD)
      (Set.Icc 0 x) := (continuous_stationaryQuadratic_x _ _ _ _ _ _).continuousOn
  have hivt := intermediate_value_Icc' hx.1 hcont ⟨le_of_lt hq_neg, le_of_lt hx0_pos⟩
  obtain ⟨y, hy, hy0⟩ := hivt
  have hy_ne : y ≠ snowdriftStationary64 τC τD := by
    rcases eq_or_lt_of_le hle with hEq | hLt
    · intro hyeq
      rw [hyeq, ← hEq] at hy0
      linarith
    · intro hyeq
      linarith [hy.2]
  rcases lt_or_eq_of_le hτD with hlt_th | rfl
  · exact hy_ne (snowdrift64_stationaryQuadratic_unique_in_Icc hτC hlt_th
      ⟨hy.1, hy.2.trans hx.2⟩ hy0)
  · have hq_fac : stationaryQuadratic (6 - 4 / 2) (6 - 4) 6 0 τC (snowdriftThreshold τC) y =
        (4 / 3) * (τC + 1) * (y - 1) * (y - 3 / 2) := by
      rw [stationaryQuadratic_def, snowdrift64_alphaCoeff, snowdrift64_betaCoeff,
        snowdrift64_gammaCoeff, snowdriftThreshold_def]
      ring
    rw [hq_fac, mul_eq_zero, mul_eq_zero] at hy0
    have hy1 : y = 1 := by
      rcases hy0 with (h1 | h1) | h1
      · have : τC + 1 = 0 := (mul_eq_zero.mp h1).resolve_left (by norm_num)
        linarith
      · linarith
      · linarith [hy.2, hx.2]
    rw [snowdriftStationary64_at_threshold hτC] at hy_ne
    exact hy_ne hy1

private lemma snowdrift64_lt_of_quadratic_pos {τC τD x : ℝ} (hτC : 0 ≤ τC)
    (hτD : τD < snowdriftThreshold τC) (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hq_pos : 0 < stationaryQuadratic (6 - 4 / 2) (6 - 4) 6 0 τC τD x) :
    x < snowdriftStationary64 τC τD := by
  have hx1_neg : stationaryQuadratic (6 - 4 / 2) (6 - 4) 6 0 τC τD 1 < 0 := by
    rw [stationaryQuadratic_def, snowdrift64_alphaCoeff, snowdrift64_betaCoeff,
      snowdrift64_gammaCoeff]
    rw [snowdriftThreshold_def] at hτD
    linarith
  by_contra hge
  push Not at hge
  have hcont : ContinuousOn (stationaryQuadratic (6 - 4 / 2) (6 - 4) 6 0 τC τD)
      (Set.Icc x 1) := (continuous_stationaryQuadratic_x _ _ _ _ _ _).continuousOn
  have hivt := intermediate_value_Icc' hx.2 hcont ⟨le_of_lt hx1_neg, le_of_lt hq_pos⟩
  obtain ⟨y, hy, hy0⟩ := hivt
  have hy_eq := snowdrift64_stationaryQuadratic_unique_in_Icc hτC hτD
    ⟨hx.1.trans hy.1, hy.2⟩ hy0
  rcases eq_or_lt_of_le hge with hEq | hLt
  · rw [← hEq] at hq_pos
    rw [stationaryQuadratic_snowdrift64 hτC (le_of_lt hτD)] at hq_pos
    linarith
  · linarith [hy.1]

/-- **Sign of the stationary quadratic below $\bar{x}$**:
for $\tau_C \ge 0$, $\tau_D < \tau_D^*(\tau_C)$, and $x \in [0, 1]$,
$x < \bar{x} \implies \alpha x^2 + \beta x + \gamma > 0$. -/
theorem snowdrift64_stationaryQuadratic_pos_of_lt {τC τD x : ℝ} (hτC : 0 ≤ τC)
    (hτD : τD < snowdriftThreshold τC) (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hlt : x < snowdriftStationary64 τC τD) :
    0 < stationaryQuadratic (6 - 4 / 2) (6 - 4) 6 0 τC τD x := by
  by_contra hle
  push Not at hle
  rcases lt_or_eq_of_le hle with hneg | h0
  · exact absurd (snowdrift64_quadratic_root_sign hτC (le_of_lt hτD) ⟨hx0, hx1⟩ hneg)
      (not_lt.mpr (le_of_lt hlt))
  · exact (ne_of_lt hlt)
      (snowdrift64_stationaryQuadratic_unique_in_Icc hτC hτD ⟨hx0, hx1⟩ h0)

/-- **Sign of the stationary quadratic above $\bar{x}$**:
for $\tau_C \ge 0$, $\tau_D < \tau_D^*(\tau_C)$, and $x \in [0, 1]$,
$\bar{x} < x \implies \alpha x^2 + \beta x + \gamma < 0$. -/
theorem snowdrift64_stationaryQuadratic_neg_of_gt {τC τD x : ℝ} (hτC : 0 ≤ τC)
    (hτD : τD < snowdriftThreshold τC) (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hgt : snowdriftStationary64 τC τD < x) :
    stationaryQuadratic (6 - 4 / 2) (6 - 4) 6 0 τC τD x < 0 := by
  by_contra hge
  push Not at hge
  rcases lt_or_eq_of_le hge with hpos | h0
  · exact absurd (snowdrift64_lt_of_quadratic_pos hτC hτD ⟨hx0, hx1⟩ hpos)
      (not_lt.mpr (le_of_lt hgt))
  · exact (ne_of_gt hgt)
      (snowdrift64_stationaryQuadratic_unique_in_Icc hτC hτD ⟨hx0, hx1⟩ h0.symm)

/-- **Positivity above threshold ($\tau_D \ge \tau_D^*(\tau_C)$)**: for all $\tau_C \ge 0$,
$\tau_D \ge (10\tau_C + 1)/9$, and $x \in [0, 1)$, the stationary quadratic numerator
$\alpha x^2 + \beta x + \gamma$ is strictly positive. -/
theorem snowdrift64_stationaryQuadratic_pos_of_ge_threshold {τC τD x : ℝ} (hτC : 0 ≤ τC)
    (hτD : snowdriftThreshold τC ≤ τD) (hx0 : 0 ≤ x) (hx1 : x < 1) :
    0 < stationaryQuadratic (6 - 4 / 2) (6 - 4) 6 0 τC τD x := by
  have h1 : 0 < stationaryQuadratic (6 - 4 / 2) (6 - 4) 6 0 τC (snowdriftThreshold τC) x := by
    have hq_fac : stationaryQuadratic (6 - 4 / 2) (6 - 4) 6 0 τC (snowdriftThreshold τC) x =
        (4 / 3) * (τC + 1) * (1 - x) * (3 / 2 - x) := by
      rw [stationaryQuadratic_def, snowdrift64_alphaCoeff, snowdrift64_betaCoeff,
        snowdrift64_gammaCoeff, snowdriftThreshold_def]
      ring
    rw [hq_fac]
    exact mul_pos (mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith)) (by linarith)
  have hdiff : stationaryQuadratic (6 - 4 / 2) (6 - 4) 6 0 τC τD x -
      stationaryQuadratic (6 - 4 / 2) (6 - 4) 6 0 τC (snowdriftThreshold τC) x =
      6 * (τD - snowdriftThreshold τC) * x * (2 * x + 1) := by
    rw [stationaryQuadratic_def, snowdrift64_alphaCoeff, snowdrift64_betaCoeff,
      snowdrift64_gammaCoeff]
    rw [stationaryQuadratic_def, snowdrift64_alphaCoeff, snowdrift64_betaCoeff,
      snowdrift64_gammaCoeff]
    ring
  have hnonneg : 0 ≤ 6 * (τD - snowdriftThreshold τC) * x * (2 * x + 1) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) hx0) (by linarith)
  linarith

private lemma snowdrift64_denomC_pos {τC x : ℝ} (hτC : 0 ≤ τC) (hx0 : 0 ≤ x) :
    0 < 1 + τC * (6 - 4 / 2 - (6 - 4)) * x + (6 - 4) * τC := by
  nlinarith

private lemma snowdrift64_denomD_pos {τD x : ℝ} (hτD : 0 ≤ τD) (hx0 : 0 ≤ x) :
    0 < 1 + τD * (6 - 0) * x + 0 * τD := by
  nlinarith

/-- Unconditional positivity of `smallDelayK` for the $(6, 4)$ Snowdrift game for all
$\tau_C, \tau_D \ge 0$ and $x \in [0, 1]$: since $1 - x(1-x) \frac{6\tau_D}{1 + 6\tau_D x} =
\frac{1 + 6\tau_D x^2}{1 + 6\tau_D x} > 0$ and the $\tau_C$-term is non-negative,
`smallDelayK > 0` holds unconditionally. -/
theorem snowdrift64_smallDelayK_pos {τC τD x : ℝ} (hτC : 0 ≤ τC) (hτD : 0 ≤ τD)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 < smallDelayK (6 - 4 / 2) (6 - 4) 6 0 τC τD x := by
  rw [smallDelayK_def]
  have hDC := snowdrift64_denomC_pos hτC hx0
  have hDD := snowdrift64_denomD_pos hτD hx0
  have htermC : 0 ≤ x * (1 - x) * ((6 - 4 / 2 - (6 - 4)) * τC /
      (1 + τC * (6 - 4 / 2 - (6 - 4)) * x + (6 - 4) * τC)) := by
    have hnum : 0 ≤ (6 - 4 / 2 - (6 - 4)) * τC := by linarith
    exact mul_nonneg (mul_nonneg hx0 (by linarith)) (div_nonneg hnum (le_of_lt hDC))
  have htermD : 0 < 1 - x * (1 - x) *
      ((6 - 0) * τD / (1 + τD * (6 - 0) * x + 0 * τD)) := by
    have hid : 1 - x * (1 - x) * ((6 - 0) * τD / (1 + τD * (6 - 0) * x + 0 * τD)) =
        (1 + 6 * τD * x ^ 2) / (1 + τD * (6 - 0) * x + 0 * τD) := by
      field_simp [ne_of_gt hDD]
      ring
    rw [hid]
    exact div_pos (by nlinarith [sq_nonneg x]) hDD
  have hrew : 1 - x * (1 - x) *
      (-(6 - 4 / 2 - (6 - 4)) * τC /
          (1 + τC * (6 - 4 / 2 - (6 - 4)) * x + (6 - 4) * τC) +
        (6 - 0) * τD / (1 + τD * (6 - 0) * x + 0 * τD)) =
      (1 - x * (1 - x) * ((6 - 0) * τD / (1 + τD * (6 - 0) * x + 0 * τD))) +
        x * (1 - x) * ((6 - 4 / 2 - (6 - 4)) * τC /
          (1 + τC * (6 - 4 / 2 - (6 - 4)) * x + (6 - 4) * τC)) := by
    ring
  rw [hrew]
  linarith

/-- Unconditional positivity of the reduced $(6, 4)$ Snowdrift ODE vector field (12) on $(0, 1)$
when $\tau_D \ge (10\tau_C + 1)/9$ and $\tau_C \ge 0$, confirming the forward phase-line drift
toward the boundary equilibrium $x = 1$ (Section 4.1, lines 274–276). -/
theorem smallDelayRHS_snowdrift64_pos_of_ge_threshold {τC τD x : ℝ} (hτC : 0 ≤ τC)
    (hτD : snowdriftThreshold τC ≤ τD) (hx0 : 0 < x) (hx1 : x < 1) :
    0 < smallDelayRHS (6 - 4 / 2) (6 - 4) 6 0 τC τD x := by
  have hτD0 : 0 ≤ τD := by
    rw [snowdriftThreshold_def] at hτD
    linarith
  have hDC := snowdrift64_denomC_pos hτC (le_of_lt hx0)
  have hDD := snowdrift64_denomD_pos hτD0 (le_of_lt hx0)
  have hK := snowdrift64_smallDelayK_pos hτC hτD0 (le_of_lt hx0) (le_of_lt hx1)
  rw [smallDelayRHS_eq_mul_stationaryQuadratic (ne_of_gt hDC) (ne_of_gt hDD)]
  have hq := snowdrift64_stationaryQuadratic_pos_of_ge_threshold hτC hτD (le_of_lt hx0) hx1
  positivity

/-- **Monotonicity in $\tau_C$ (Section 4.1)**: for fixed $\tau_D$ with
$\tau_D < \tau_D^*(\tau_{C,1})$, as cooperation delay $\tau_C$ increases, the stationary frequency
of cooperation $\bar{x}(\tau_C, \tau_D)$ strictly decreases. -/
theorem snowdriftStationary64_strictAnti_tauC {τC₁ τC₂ τD : ℝ} (hτC₁ : 0 ≤ τC₁) (hlt : τC₁ < τC₂)
    (hτD0 : 0 ≤ τD) (hτD₁ : τD < snowdriftThreshold τC₁) :
    snowdriftStationary64 τC₂ τD < snowdriftStationary64 τC₁ τD := by
  have hτC₂ : 0 ≤ τC₂ := le_trans hτC₁ (le_of_lt hlt)
  have hτD₂ : τD < snowdriftThreshold τC₂ := by
    rw [snowdriftThreshold_def] at hτD₁ ⊢
    linarith
  set x₁ := snowdriftStationary64 τC₁ τD
  have hx₁_mem := snowdriftStationary64_mem_Ioo hτC₁ hτD₁
  have hq₁ : stationaryQuadratic (6 - 4 / 2) (6 - 4) 6 0 τC₁ τD x₁ = 0 :=
    stationaryQuadratic_snowdrift64 hτC₁ (le_of_lt hτD₁)
  have hx₁_gt : 1 / 6 < x₁ := by
    refine snowdrift64_lt_of_quadratic_pos hτC₁ hτD₁ ⟨by norm_num, by norm_num⟩ ?_
    rw [stationaryQuadratic_def, snowdrift64_alphaCoeff, snowdrift64_betaCoeff,
      snowdrift64_gammaCoeff]
    linarith
  have hdiff : stationaryQuadratic (6 - 4 / 2) (6 - 4) 6 0 τC₂ τD x₁ -
      stationaryQuadratic (6 - 4 / 2) (6 - 4) 6 0 τC₁ τD x₁ =
      2 * (τC₂ - τC₁) * (1 - 6 * x₁) * (x₁ + 1) := by
    rw [stationaryQuadratic_def, snowdrift64_alphaCoeff, snowdrift64_betaCoeff,
      snowdrift64_gammaCoeff]
    rw [stationaryQuadratic_def, snowdrift64_alphaCoeff, snowdrift64_betaCoeff,
      snowdrift64_gammaCoeff]
    ring
  have hq₂_neg : stationaryQuadratic (6 - 4 / 2) (6 - 4) 6 0 τC₂ τD x₁ < 0 := by
    have h1 : 2 * (τC₂ - τC₁) * (1 - 6 * x₁) * (x₁ + 1) < 0 := by
      refine mul_neg_of_neg_of_pos ?_ (by linarith [hx₁_mem.1])
      exact mul_neg_of_pos_of_neg (by linarith) (by linarith)
    linarith
  exact snowdrift64_quadratic_root_sign hτC₂ (le_of_lt hτD₂)
    ⟨le_of_lt hx₁_mem.1, le_of_lt hx₁_mem.2⟩ hq₂_neg

/-- **Monotonicity in $\tau_D$ (Section 4.1)**: for fixed $\tau_C \ge 0$, as defection delay
$\tau_D$ increases (up to $\tau_D^*(\tau_C)$), the stationary frequency of cooperation
$\bar{x}(\tau_C, \tau_D)$ strictly increases. -/
theorem snowdriftStationary64_strictMono_tauD {τC τD₁ τD₂ : ℝ} (hτC : 0 ≤ τC)
    (hlt : τD₁ < τD₂) (hτD₂ : τD₂ ≤ snowdriftThreshold τC) :
    snowdriftStationary64 τC τD₁ < snowdriftStationary64 τC τD₂ := by
  have hτD₁_lt : τD₁ < snowdriftThreshold τC := lt_of_lt_of_le hlt hτD₂
  set x₁ := snowdriftStationary64 τC τD₁
  have hx₁_mem := snowdriftStationary64_mem_Ioo hτC hτD₁_lt
  have hq₁ : stationaryQuadratic (6 - 4 / 2) (6 - 4) 6 0 τC τD₁ x₁ = 0 :=
    stationaryQuadratic_snowdrift64 hτC (le_of_lt hτD₁_lt)
  have hdiff : stationaryQuadratic (6 - 4 / 2) (6 - 4) 6 0 τC τD₂ x₁ -
      stationaryQuadratic (6 - 4 / 2) (6 - 4) 6 0 τC τD₁ x₁ =
      6 * (τD₂ - τD₁) * x₁ * (2 * x₁ + 1) := by
    rw [stationaryQuadratic_def, snowdrift64_alphaCoeff, snowdrift64_betaCoeff,
      snowdrift64_gammaCoeff]
    rw [stationaryQuadratic_def, snowdrift64_alphaCoeff, snowdrift64_betaCoeff,
      snowdrift64_gammaCoeff]
    ring
  have hq₂_pos : 0 < stationaryQuadratic (6 - 4 / 2) (6 - 4) 6 0 τC τD₂ x₁ := by
    have hpos : 0 < 6 * (τD₂ - τD₁) * x₁ * (2 * x₁ + 1) :=
      mul_pos (mul_pos (mul_pos (by norm_num) (by linarith)) hx₁_mem.1) (by linarith [hx₁_mem.1])
    linarith
  rcases lt_or_eq_of_le hτD₂ with hlt_th | rfl
  · exact snowdrift64_lt_of_quadratic_pos hτC hlt_th
      ⟨le_of_lt hx₁_mem.1, le_of_lt hx₁_mem.2⟩ hq₂_pos
  · rw [snowdriftStationary64_at_threshold hτC]
    exact hx₁_mem.2

/-- Exact threshold $\tau^* = 1/8 = 0.125$ on the Figure 1(c) slice $\tau_D = 2\tau, \tau_C = \tau$.
-/
theorem snowdrift64_fig1c_threshold :
    2 * (1 / 8 : ℝ) = snowdriftThreshold (1 / 8 : ℝ) := by
  rw [snowdriftThreshold_def]
  norm_num

/-- On the Figure 1(c) slice $\tau_D = 2\tau, \tau_C = \tau$, the interior equilibrium reaches $1$
at $\tau^* = 1/8$. -/
theorem snowdrift64_fig1c_at_one_eighth :
    snowdriftStationary64 (1 / 8) (2 * (1 / 8)) = 1 := by
  rw [snowdrift64_fig1c_threshold]
  exact snowdriftStationary64_at_threshold (by norm_num)

/-- On the Figure 1(c) slice $\tau_D = 2\tau, \tau_C = \tau$, the stationary cooperation frequency
strictly increases on $[0, 1/8]$. -/
theorem snowdrift64_fig1c_strictMono {τ₁ τ₂ : ℝ} (hτ₁ : 0 ≤ τ₁) (hlt : τ₁ < τ₂)
    (hτ₂ : τ₂ ≤ 1 / 8) :
    snowdriftStationary64 τ₁ (2 * τ₁) < snowdriftStationary64 τ₂ (2 * τ₂) := by
  have hth₁ : 2 * τ₁ < snowdriftThreshold τ₁ := by rw [snowdriftThreshold_def]; linarith
  have hth₂ : 2 * τ₂ ≤ snowdriftThreshold τ₂ := by rw [snowdriftThreshold_def]; linarith
  set x₁ := snowdriftStationary64 τ₁ (2 * τ₁)
  have hx₁_mem := snowdriftStationary64_mem_Ioo hτ₁ hth₁
  have hq₁ : stationaryQuadratic (6 - 4 / 2) (6 - 4) 6 0 τ₁ (2 * τ₁) x₁ = 0 :=
    stationaryQuadratic_snowdrift64 hτ₁ (le_of_lt hth₁)
  -- At (τ₁, 2τ₁), q(x₁) = τ₁(12 x₁² + 2 x₁ + 2) + (2 - 4 x₁) = 0; since 12 x₁² + 2 x₁ + 2 > 0,
  -- the τ-derivative of stationaryQuadratic along (τ, 2τ) is unconditionally strictly positive!
  have hdiff : stationaryQuadratic (6 - 4 / 2) (6 - 4) 6 0 τ₂ (2 * τ₂) x₁ -
      stationaryQuadratic (6 - 4 / 2) (6 - 4) 6 0 τ₁ (2 * τ₁) x₁ =
      (τ₂ - τ₁) * (12 * x₁ ^ 2 + 2 * x₁ + 2) := by
    rw [stationaryQuadratic_def, snowdrift64_alphaCoeff, snowdrift64_betaCoeff,
      snowdrift64_gammaCoeff]
    rw [stationaryQuadratic_def, snowdrift64_alphaCoeff, snowdrift64_betaCoeff,
      snowdrift64_gammaCoeff]
    ring
  have hpos_slope : 0 < (τ₂ - τ₁) * (12 * x₁ ^ 2 + 2 * x₁ + 2) :=
    mul_pos (by linarith) (by nlinarith [hx₁_mem.1])
  have hq₂_pos : 0 < stationaryQuadratic (6 - 4 / 2) (6 - 4) 6 0 τ₂ (2 * τ₂) x₁ := by
    linarith
  rcases lt_or_eq_of_le hτ₂ with hlt₂ | rfl
  · have hth₂' : 2 * τ₂ < snowdriftThreshold τ₂ := by rw [snowdriftThreshold_def]; linarith
    exact snowdrift64_lt_of_quadratic_pos (by linarith) hth₂'
      ⟨le_of_lt hx₁_mem.1, le_of_lt hx₁_mem.2⟩ hq₂_pos
  · rw [show (2 * (1 / 8) : ℝ) = snowdriftThreshold (1 / 8) from snowdrift64_fig1c_threshold,
      snowdriftStationary64_at_threshold (by norm_num)]
    exact hx₁_mem.2

/-- On the Figure 1(d) slice $\tau_C = 2\tau, \tau_D = \tau$ ($\tau \ge 0$), the state always
remains strictly below the threshold $\tau_D^*(2\tau)$. -/
theorem snowdrift64_fig1d_strictly_below_one {τ : ℝ} (hτ : 0 ≤ τ) :
    τ < snowdriftThreshold (2 * τ) := by
  rw [snowdriftThreshold_def]
  linarith

/-- On the Figure 1(d) slice $\tau_C = 2\tau, \tau_D = \tau$, the stationary cooperation frequency
strictly decreases as $\tau \ge 0$ increases. -/
theorem snowdrift64_fig1d_strictAnti {τ₁ τ₂ : ℝ} (hτ₁ : 0 ≤ τ₁) (hlt : τ₁ < τ₂) :
    snowdriftStationary64 (2 * τ₂) τ₂ < snowdriftStationary64 (2 * τ₁) τ₁ := by
  have hτ₂ : 0 ≤ τ₂ := le_trans hτ₁ (le_of_lt hlt)
  have hlt_th₁ := snowdrift64_fig1d_strictly_below_one hτ₁
  have hlt_th₂ := snowdrift64_fig1d_strictly_below_one hτ₂
  set x₁ := snowdriftStationary64 (2 * τ₁) τ₁
  have hx₁_mem := snowdriftStationary64_mem_Ioo (by linarith) hlt_th₁
  have hq₁ : stationaryQuadratic (6 - 4 / 2) (6 - 4) 6 0 (2 * τ₁) τ₁ x₁ = 0 :=
    stationaryQuadratic_snowdrift64 (by linarith) (le_of_lt hlt_th₁)
  -- For τ₁ = 0, x₁ = 1/2 gives -12 x₁² - 14 x₁ + 4 = -6 < 0; for τ₁ > 0, q(1/2) < 0 gives
  -- x₁ < 1/2, so 2 - 4 x₁ > 0 and τ₁ (-12 x₁² - 14 x₁ + 4) = -(2 - 4 x₁) < 0.
  have hslope_neg : -12 * x₁ ^ 2 - 14 * x₁ + 4 < 0 := by
    rcases eq_or_lt_of_le hτ₁ with rfl | hpos₁
    · have hx0 : x₁ = 1 / 2 := by
        change snowdriftStationary64 (2 * 0) 0 = 1 / 2
        rw [mul_zero]
        exact snowdriftStationary64_self le_rfl
      rw [hx0]
      norm_num
    · have hx_lt_half : x₁ < 1 / 2 := by
        refine snowdrift64_quadratic_root_sign (by linarith) (le_of_lt hlt_th₁)
          ⟨by norm_num, by norm_num⟩ ?_
        rw [stationaryQuadratic_def, snowdrift64_alphaCoeff, snowdrift64_betaCoeff,
          snowdrift64_gammaCoeff]
        linarith
      have hdecomp : stationaryQuadratic (6 - 4 / 2) (6 - 4) 6 0 (2 * τ₁) τ₁ x₁ =
          τ₁ * (-12 * x₁ ^ 2 - 14 * x₁ + 4) + (2 - 4 * x₁) := by
        rw [stationaryQuadratic_def, snowdrift64_alphaCoeff, snowdrift64_betaCoeff,
          snowdrift64_gammaCoeff]
        ring
      have h2_4x : 0 < 2 - 4 * x₁ := by linarith
      have hmul_neg : τ₁ * (-12 * x₁ ^ 2 - 14 * x₁ + 4) < 0 := by linarith
      exact (mul_pos_iff.mp (by linarith : 0 < τ₁ * -(-12 * x₁ ^ 2 - 14 * x₁ + 4))).elim
        (fun ⟨_, h⟩ ↦ by linarith) (fun ⟨h1, _⟩ ↦ absurd hpos₁ (not_lt.mpr (le_of_lt h1)))
  have hdiff : stationaryQuadratic (6 - 4 / 2) (6 - 4) 6 0 (2 * τ₂) τ₂ x₁ -
      stationaryQuadratic (6 - 4 / 2) (6 - 4) 6 0 (2 * τ₁) τ₁ x₁ =
      (τ₂ - τ₁) * (-12 * x₁ ^ 2 - 14 * x₁ + 4) := by
    rw [stationaryQuadratic_def, snowdrift64_alphaCoeff, snowdrift64_betaCoeff,
      snowdrift64_gammaCoeff]
    rw [stationaryQuadratic_def, snowdrift64_alphaCoeff, snowdrift64_betaCoeff,
      snowdrift64_gammaCoeff]
    ring
  have hq₂_neg : stationaryQuadratic (6 - 4 / 2) (6 - 4) 6 0 (2 * τ₂) τ₂ x₁ < 0 := by
    have h1 : (τ₂ - τ₁) * (-12 * x₁ ^ 2 - 14 * x₁ + 4) < 0 :=
      mul_neg_of_pos_of_neg (by linarith) hslope_neg
    linarith
  exact snowdrift64_quadratic_root_sign (by linarith) (le_of_lt hlt_th₂)
    ⟨le_of_lt hx₁_mem.1, le_of_lt hx₁_mem.2⟩ hq₂_neg

/-- Unconditional positivity of the reduced $(6, 4)$ Snowdrift ODE vector field (12) on
$(0, \bar{x})$ when $\tau_C, \tau_D \ge 0$ and $\tau_D < \tau_D^*(\tau_C)$. -/
theorem smallDelayRHS_snowdrift64_pos_of_lt {τC τD x : ℝ} (hτC : 0 ≤ τC) (hτD0 : 0 ≤ τD)
    (hτD : τD < snowdriftThreshold τC) (hx0 : 0 < x)
    (hx_lt : x < snowdriftStationary64 τC τD) :
    0 < smallDelayRHS (6 - 4 / 2) (6 - 4) 6 0 τC τD x := by
  have hx_mem := snowdriftStationary64_mem_Ioo hτC hτD
  have hx1 : x ≤ 1 := le_of_lt (lt_trans hx_lt hx_mem.2)
  have hDC := snowdrift64_denomC_pos hτC (le_of_lt hx0)
  have hDD := snowdrift64_denomD_pos hτD0 (le_of_lt hx0)
  have hK := snowdrift64_smallDelayK_pos hτC hτD0 (le_of_lt hx0) hx1
  rw [smallDelayRHS_eq_mul_stationaryQuadratic (ne_of_gt hDC) (ne_of_gt hDD)]
  have hq := snowdrift64_stationaryQuadratic_pos_of_lt hτC hτD (le_of_lt hx0) hx1 hx_lt
  have h1x : 0 < 1 - x := by linarith [hx_mem.2]
  positivity

/-- Unconditional negativity of the reduced $(6, 4)$ Snowdrift ODE vector field (12) on
$(\bar{x}, 1)$ when $\tau_C, \tau_D \ge 0$ and $\tau_D < \tau_D^*(\tau_C)$. -/
theorem smallDelayRHS_snowdrift64_neg_of_gt {τC τD x : ℝ} (hτC : 0 ≤ τC) (hτD0 : 0 ≤ τD)
    (hτD : τD < snowdriftThreshold τC) (hx1 : x < 1)
    (hx_gt : snowdriftStationary64 τC τD < x) :
    smallDelayRHS (6 - 4 / 2) (6 - 4) 6 0 τC τD x < 0 := by
  have hx_mem := snowdriftStationary64_mem_Ioo hτC hτD
  have hx0 : 0 < x := lt_trans hx_mem.1 hx_gt
  have hDC := snowdrift64_denomC_pos hτC (le_of_lt hx0)
  have hDD := snowdrift64_denomD_pos hτD0 (le_of_lt hx0)
  have hK := snowdrift64_smallDelayK_pos hτC hτD0 (le_of_lt hx0) (le_of_lt hx1)
  rw [smallDelayRHS_eq_mul_stationaryQuadratic (ne_of_gt hDC) (ne_of_gt hDD)]
  have hq := snowdrift64_stationaryQuadratic_neg_of_gt hτC hτD (le_of_lt hx0) (le_of_lt hx1) hx_gt
  have hden : 0 < smallDelayK (6 - 4 / 2) (6 - 4) 6 0 τC τD x *
      (1 + τC * (6 - 4 / 2 - (6 - 4)) * x + (6 - 4) * τC) *
      (1 + τD * (6 - 0) * x + 0 * τD) :=
    mul_pos (mul_pos hK hDC) hDD
  have hnum : x * (1 - x) * stationaryQuadratic (6 - 4 / 2) (6 - 4) 6 0 τC τD x < 0 :=
    mul_neg_of_pos_of_neg (mul_pos hx0 (by linarith)) hq
  exact div_neg_of_neg_of_pos hnum hden

/-- Concrete small-delay witness for `smallDelayK > 0` and an exact interior equilibrium of the
$(6, 4)$ Snowdrift ODE (12): at $\tau_C = 0, \tau_D = 1/18 < 1/9$, $\bar{x} \in (0, 1)$,
`smallDelayK > 0`, and `smallDelayRHS = 0`. -/
theorem snowdrift64_interior_equilibrium_witness :
    ∃ (τC τD x : ℝ), 0 ≤ τC ∧ 0 ≤ τD ∧ τD < snowdriftThreshold τC ∧
      x ∈ Set.Ioo (0 : ℝ) 1 ∧
      0 < smallDelayK (6 - 4 / 2) (6 - 4) 6 0 τC τD x ∧
      smallDelayRHS (6 - 4 / 2) (6 - 4) 6 0 τC τD x = 0 := by
  have hth : (1 / 18 : ℝ) < snowdriftThreshold 0 := by
    rw [snowdriftThreshold_def]
    norm_num
  have hx := snowdriftStationary64_mem_Ioo (τC := 0) (τD := 1 / 18) le_rfl hth
  have hKpos := snowdrift64_smallDelayK_pos (τC := 0) (τD := 1 / 18) le_rfl (by norm_num)
    (le_of_lt hx.1) (le_of_lt hx.2)
  refine ⟨0, 1 / 18, snowdriftStationary64 0 (1 / 18), le_rfl, by norm_num, hth, hx, hKpos, ?_⟩
  have hDC := snowdrift64_denomC_pos (τC := 0) le_rfl (le_of_lt hx.1)
  have hDD := snowdrift64_denomD_pos (τD := 1 / 18) (by norm_num) (le_of_lt hx.1)
  rw [smallDelayRHS_eq_zero_iff_stationaryQuadratic (ne_of_gt hx.1) (ne_of_lt hx.2)
    (ne_of_gt hDC) (ne_of_gt hDD) (ne_of_gt hKpos)]
  exact stationaryQuadratic_snowdrift64 le_rfl (le_of_lt hth)

end Papers.arxiv_2303_08200
