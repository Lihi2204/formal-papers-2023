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
# Stag-Hunt Game with Strategy-Dependent Small Time Delays

This module formalizes Subsection 4.2 (`\label{sec:4}`, Stag-hunt game) of Jacek Miękisz,
Javad Mohamadichamgavi, and Raffi Vardanyan,
*"Small time delay approximation in replicator dynamics"* (`arXiv:2303.08200v1`):

- **Payoff matrix and general parameters ($s > h$)**: `stagHuntMatrix s h` with $a = s$,
  $b = 0$, $c = h$, $d = h$, standing coordination condition `h < s`, exact verification that
  `alphaCoeff = 0`, `betaCoeff = τD * s * h - τC * s * (h - 1) + s`, `gammaCoeff = -τD * h - h`,
  and general interior stationary state Equation (16):
  $$\bar{x}(\tau_C, \tau_D) = \frac{h(\tau_D + 1)}{s + h s (\tau_D - \tau_C) + s \tau_C}.$$
- **Benchmark case $s = 5, h = 3$ and critical threshold $\tau_C^* = (12\tau_D + 2)/10$**:
  - `stagHuntStationary 5 3 τC τD = 3 * (τD + 1) / (5 + 15 * τD - 10 * τC)`,
    agreeing with the general solution of Equation (13).
  - $\bar{x}_{5,3} \in (0, 1)$ for $0 \le \tau_D$ and $\tau_C < (12\tau_D + 2)/10$
    (including $\tau_C^* = 0.2$ when $\tau_D = 0$).
  - Continuity on $\{(\tau_C, \tau_D) \mid 0 \le \tau_D \land \tau_C \le (12\tau_D + 2)/10\}$.
  - Strict monotonicity: strictly increasing in $\tau_C$ and strictly decreasing in $\tau_D$
    (bigger delay of a strategy yields a smaller basin of attraction, since the basin of
    attraction of $C$ is $(\bar{x}, 1]$ and of $D$ is $[0, \bar{x})$).
  - Exact diagonal slices corresponding to Figure 2 (`\label{fig3}`, `sh.PDF`):
    (a) $\tau_D = 0$ ($\tau_C^* = 0.2$), (b) $\tau_C = 0$, (c) $\tau_D = 2\tau, \tau_C = \tau$,
    and (d) $\tau_C = 2\tau, \tau_D = \tau$ ($\tau^* = 1/4 = 0.25$).
  - Phase-line instability of $\bar{x}$ and repulsion toward $D$-players ($x = 0$) above
    threshold: `smallDelayRHS` is unconditionally negative below $\bar{x}$ and positive above
    $\bar{x}$ for $\tau_C < \tau_C^*$, and strictly negative on all of $(0, 1)$ for
    $\tau_C \ge (12\tau_D + 2)/10$ (with $\tau_D \ge 0$).
- **Counterexamples documenting source discrepancy (`smalldelaysBioPhysMath.tex:311`)**:
  line 311 states *"for $\tau_C = 0$, the stable interior stationary state increases as $\tau_D$
  increases and it disappears as $\tau_C > \tau_C^* = 0.2$"*. In fact, for the Stag-hunt game
  (as lines 280 and 311–312 themselves state elsewhere), the interior equilibrium is **unstable**
  (not stable), and at $\tau_C = 0$ the equilibrium
  $\bar{x}(0, \tau_D) = 3(\tau_D + 1)/(5 + 15\tau_D)$ is **strictly decreasing** in $\tau_D$
  (from $3/5$ at $\tau_D = 0$ down toward $1/5$). We prove both counterexamples
  `erratum_stagHunt_tauC_zero_anti` and `erratum_stagHunt_interior_unstable`.

## Main declarations

- `Papers.arxiv_2303_08200.stagHuntMatrix`: Stag-hunt payoff matrix $U_2$.
- `Papers.arxiv_2303_08200.stagHuntStationary`: general Equation (16) formula.
- `Papers.arxiv_2303_08200.stagHuntThreshold`: threshold $\tau_C^* = (12\tau_D + 2)/10$.
- `Papers.arxiv_2303_08200.stagHuntStationary53_mem_Ioo`,
  `Papers.arxiv_2303_08200.stagHuntStationary53_strictMono_tauC`,
  `Papers.arxiv_2303_08200.stagHuntStationary53_strictAnti_tauD`,
  `Papers.arxiv_2303_08200.stagHunt53_smallDelayK_ge_one`,
  `Papers.arxiv_2303_08200.smallDelayRHS_stagHunt53_neg_of_ge_threshold`: full analytic
  analysis of the Stag-hunt game.
- `Papers.arxiv_2303_08200.erratum_stagHunt_tauC_zero_anti`,
  `Papers.arxiv_2303_08200.erratum_stagHunt_interior_unstable`: formal disproofs of the
  line 311 wording slip.

## Source correspondence

- `smalldelaysBioPhysMath.tex` lines 278–313 (`\label{sec:4}`, `sh.PDF`).

## Formalization Notes

- `smalldelaysBioPhysMath.tex` line 311 ("for $\tau_C = 0$, the stable interior stationary state
  increases as $\tau_D$ increases"): formalized disproofs in `erratum_stagHunt_tauC_zero_anti`
  and `erratum_stagHunt_interior_unstable`.
-/

@[expose] public section

namespace Papers.arxiv_2303_08200

/-! ### General Stag-Hunt Game ($s > h$) and Equation (16) -/

/-- Payoff matrix $U_2 = \begin{pmatrix} s & 0 \\ h & h \end{pmatrix}$ for the Stag-hunt game
(Subsection 4.2). -/
noncomputable def stagHuntMatrix (s h : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  payoffMatrix s 0 h h

/-- Definitional unfolding of `stagHuntMatrix`. -/
theorem stagHuntMatrix_def (s h : ℝ) :
    stagHuntMatrix s h = payoffMatrix s 0 h h := rfl

/-- Under $0 < h$ and $h < s$, the Stag-hunt game satisfies `HasUniqueInteriorNash`
(coordination branch: $h < s$ and $0 < h$). -/
theorem hasUniqueInteriorNash_stagHunt {s h : ℝ} (hh : 0 < h) (hhs : h < s) :
    HasUniqueInteriorNash s 0 h h :=
  Or.inr ⟨hhs, hh⟩

/-- Delay-free interior equilibrium for Stag-hunt $U_2$: $\bar{x}_0 = h / s$. -/
theorem noDelayInteriorEquilibrium_stagHunt (s h : ℝ) :
    noDelayInteriorEquilibrium s 0 h h = h / s := by
  rw [noDelayInteriorEquilibrium_def, zero_sub, show -h + h - s = -s by ring, neg_div_neg_eq]

/-- Coefficient $\alpha = 0$ identically for any Stag-hunt game $U_2$. -/
theorem stagHunt_alphaCoeff (s h τC τD : ℝ) :
    alphaCoeff s 0 h h τC τD = 0 := by
  rw [alphaCoeff_def]
  ring

/-- Coefficient $\beta = \tau_D s h - \tau_C s (h - 1) + s$ for the Stag-hunt game $U_2$. -/
theorem stagHunt_betaCoeff (s h τC τD : ℝ) :
    betaCoeff s 0 h h τC τD = τD * s * h - τC * s * (h - 1) + s := by
  rw [betaCoeff_def]
  ring

/-- Coefficient $\gamma = -\tau_D h - h$ for the Stag-hunt game $U_2$. -/
theorem stagHunt_gammaCoeff (h τC τD : ℝ) :
    gammaCoeff 0 h τC τD = -τD * h - h := by
  rw [gammaCoeff_def]
  ring

/-- General interior stationary state for the Stag-hunt game (Equation 16):
$$\bar{x} = \frac{h (\tau_D + 1)}{s + h s (\tau_D - \tau_C) + s \tau_C}.$$ -/
noncomputable def stagHuntStationary (s h τC τD : ℝ) : ℝ :=
  h * (τD + 1) / (s + h * s * (τD - τC) + s * τC)

/-- Definitional unfolding of `stagHuntStationary`. -/
theorem stagHuntStationary_def (s h τC τD : ℝ) :
    stagHuntStationary s h τC τD = h * (τD + 1) / (s + h * s * (τD - τC) + s * τC) := rfl

/-- Characterization of Equation (13) for the general Stag-hunt game: when the linear coefficient
$\beta = s + h s (\tau_D - \tau_C) + s \tau_C \ne 0$, the unique root of `stationaryQuadratic`
is Equation (16). -/
theorem stagHunt_stationaryQuadratic_eq_zero_iff {s h τC τD x : ℝ}
    (hβ : s + h * s * (τD - τC) + s * τC ≠ 0) :
    stationaryQuadratic s 0 h h τC τD x = 0 ↔ x = stagHuntStationary s h τC τD := by
  rw [stationaryQuadratic_def, stagHunt_alphaCoeff, stagHunt_betaCoeff, stagHunt_gammaCoeff,
    stagHuntStationary_def]
  have hlin : 0 * x ^ 2 + (τD * s * h - τC * s * (h - 1) + s) * x + (-τD * h - h) =
      (s + h * s * (τD - τC) + s * τC) * x - h * (τD + 1) := by ring
  rw [hlin, sub_eq_zero]
  constructor
  · intro heq
    rw [eq_div_iff hβ]
    linarith
  · intro hx
    rw [hx, mul_div_cancel₀ _ hβ]

/-- For equal delays $\tau_C = \tau_D = \tau$ (with $s \ne 0$ and $\tau + 1 \ne 0$), Equation (16)
reduces to the delay-free equilibrium $h / s$. -/
theorem stagHuntStationary_self {s h τ : ℝ} (hs : s ≠ 0) (hτ : τ + 1 ≠ 0) :
    stagHuntStationary s h τ τ = h / s := by
  rw [stagHuntStationary_def]
  have hden : s + h * s * (τ - τ) + s * τ = s * (τ + 1) := by ring
  rw [hden]
  field_simp [hs, hτ]

/-! ### Benchmark Parameters $s = 5, h = 3$ and Threshold $\tau_C^* = (12\tau_D + 2)/10$ -/

/-- Critical cooperation-delay threshold $\tau_C^*(\tau_D) = \frac{12 \tau_D + 2}{10}$ for the
Stag-hunt game with $s = 5, h = 3$ (Section 4.2, line 311). -/
noncomputable def stagHuntThreshold (τD : ℝ) : ℝ :=
  (12 * τD + 2) / 10

/-- Definitional unfolding of `stagHuntThreshold`. -/
theorem stagHuntThreshold_def (τD : ℝ) :
    stagHuntThreshold τD = (12 * τD + 2) / 10 := rfl

@[simp]
theorem stagHuntThreshold_zero : stagHuntThreshold 0 = 0.2 := by
  rw [stagHuntThreshold_def]
  norm_num

/-- Simplified stationary formula for $s = 5, h = 3$:
$\bar{x}_{5,3}(\tau_C, \tau_D) = \frac{3(\tau_D + 1)}{5 + 15\tau_D - 10\tau_C}$. -/
theorem stagHuntStationary_5_3 (τC τD : ℝ) :
    stagHuntStationary 5 3 τC τD = 3 * (τD + 1) / (5 + 15 * τD - 10 * τC) := by
  rw [stagHuntStationary_def]
  ring_nf

/-- Whenever $\tau_C \le \tau_C^*(\tau_D)$, the denominator satisfies
$3(\tau_D + 1) \le 5 + 15\tau_D - 10\tau_C$. -/
theorem stagHunt53_denom_ge {τC τD : ℝ} (hτC : τC ≤ stagHuntThreshold τD) :
    3 * (τD + 1) ≤ 5 + 15 * τD - 10 * τC := by
  rw [stagHuntThreshold_def] at hτC
  linarith

/-- Whenever $\tau_D \ge 0$ and $\tau_C \le \tau_C^*(\tau_D)$, the denominator
$5 + 15\tau_D - 10\tau_C$ is strictly positive. -/
theorem stagHunt53_denom_pos {τC τD : ℝ} (hτD : 0 ≤ τD) (hτC : τC ≤ stagHuntThreshold τD) :
    0 < 5 + 15 * τD - 10 * τC := by
  have h1 := stagHunt53_denom_ge hτC
  linarith

/-- On the sub-threshold region $\tau_D \ge 0$, $\tau_C < \tau_C^*(\tau_D)$, the stationary state
$\bar{x}_{5,3}(\tau_C, \tau_D)$ lies strictly in $(0, 1)$, reaching $1$ at
$\tau_C = \tau_C^*(\tau_D)$. -/
theorem stagHuntStationary53_mem_Ioo {τC τD : ℝ} (hτD : 0 ≤ τD)
    (hτC : τC < stagHuntThreshold τD) :
    stagHuntStationary 5 3 τC τD ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [stagHuntStationary_5_3, Set.mem_Ioo]
  have hden := stagHunt53_denom_pos hτD (le_of_lt hτC)
  rw [stagHuntThreshold_def] at hτC
  constructor
  · exact div_pos (by linarith) hden
  · rw [div_lt_one hden]
    linarith

/-- At the critical threshold $\tau_C = \tau_C^*(\tau_D)$, the interior stationary state reaches
the upper boundary value $1$. -/
theorem stagHuntStationary53_at_threshold {τD : ℝ} (hτD : 0 ≤ τD) :
    stagHuntStationary 5 3 (stagHuntThreshold τD) τD = 1 := by
  rw [stagHuntStationary_5_3, stagHuntThreshold_def]
  have hden : 5 + 15 * τD - 10 * ((12 * τD + 2) / 10) = 3 * (τD + 1) := by ring
  rw [hden]
  exact div_self (by linarith)

/-- **Continuous dependence on $(\tau_C, \tau_D)$**: `stagHuntStationary 5 3` is continuous on the
sub-threshold region $\{(\tau_C, \tau_D) \mid 0 \le \tau_D \land \tau_C \le \tau_C^*(\tau_D)\}$. -/
theorem continuousOn_stagHuntStationary53 :
    ContinuousOn (fun p : ℝ × ℝ ↦ stagHuntStationary 5 3 p.1 p.2)
      {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.1 ≤ stagHuntThreshold p.2} := by
  intro p hp
  have hden : 5 + 15 * p.2 - 10 * p.1 ≠ 0 :=
    ne_of_gt (stagHunt53_denom_pos hp.1 hp.2)
  refine ContinuousAt.continuousWithinAt ?_
  have heq : (fun q : ℝ × ℝ ↦ stagHuntStationary 5 3 q.1 q.2) =
      fun q : ℝ × ℝ ↦ 3 * (q.2 + 1) / (5 + 15 * q.2 - 10 * q.1) := by
    ext q
    exact stagHuntStationary_5_3 q.1 q.2
  rw [heq]
  refine ContinuousAt.div ?_ ?_ hden
  · fun_prop
  · fun_prop

/-- **Monotonicity in $\tau_C$ (Section 4.2)**: for fixed $\tau_D \ge 0$, as cooperation delay
$\tau_C$ increases (up to $\tau_C^*(\tau_D)$), the unstable threshold
$\bar{x}_{5,3}(\tau_C, \tau_D)$ strictly increases (so the basin of attraction $(\bar{x}, 1]$ of
cooperation $C$ strictly shrinks). -/
theorem stagHuntStationary53_strictMono_tauC {τC₁ τC₂ τD : ℝ} (hτD : 0 ≤ τD) (hlt : τC₁ < τC₂)
    (hτC₂ : τC₂ ≤ stagHuntThreshold τD) :
    stagHuntStationary 5 3 τC₁ τD < stagHuntStationary 5 3 τC₂ τD := by
  rw [stagHuntStationary_5_3, stagHuntStationary_5_3]
  have hden₂ := stagHunt53_denom_pos hτD hτC₂
  have hden₁ : 0 < 5 + 15 * τD - 10 * τC₁ := by linarith
  have hlt_den : 5 + 15 * τD - 10 * τC₂ < 5 + 15 * τD - 10 * τC₁ := by linarith
  exact div_lt_div_of_pos_left (by linarith) hden₂ hlt_den

/-- **Monotonicity in $\tau_D$ (Section 4.2)**: for fixed $\tau_C \ge 0$ and
$\tau_C < \tau_C^*(\tau_{D,1})$ with $\tau_{D,1} \ge 0$, as defection delay $\tau_D$ increases,
$\bar{x}_{5,3}(\tau_C, \tau_D)$ strictly decreases (so the basin of attraction $[0, \bar{x})$ of
defection $D$ strictly shrinks). -/
theorem stagHuntStationary53_strictAnti_tauD {τC τD₁ τD₂ : ℝ} (hτC : 0 ≤ τC) (hτD₁ : 0 ≤ τD₁)
    (hlt : τD₁ < τD₂) (hτC₁ : τC < stagHuntThreshold τD₁) :
    stagHuntStationary 5 3 τC τD₂ < stagHuntStationary 5 3 τC τD₁ := by
  rw [stagHuntStationary_5_3, stagHuntStationary_5_3]
  have hden₁ := stagHunt53_denom_pos hτD₁ (le_of_lt hτC₁)
  have hden₂ : 0 < 5 + 15 * τD₂ - 10 * τC := by linarith
  rw [div_lt_div_iff₀ hden₂ hden₁]
  nlinarith

/-- Exact threshold $\tau^* = 1/4 = 0.25$ on the Figure 2(d) slice
$\tau_C = 2\tau, \tau_D = \tau$ (`sh.PDF`). -/
theorem stagHunt53_fig2d_threshold :
    2 * (1 / 4 : ℝ) = stagHuntThreshold (1 / 4 : ℝ) := by
  rw [stagHuntThreshold_def]
  norm_num

/-- On the Figure 2(d) slice $\tau_C = 2\tau, \tau_D = \tau$, the interior threshold reaches $1$
at $\tau^* = 1/4$. -/
theorem stagHunt53_fig2d_at_quarter :
    stagHuntStationary 5 3 (2 * (1 / 4)) (1 / 4) = 1 := by
  rw [stagHunt53_fig2d_threshold]
  exact stagHuntStationary53_at_threshold (by norm_num)

/-- On the Figure 2(d) slice $\tau_C = 2\tau, \tau_D = \tau$, the unstable threshold strictly
increases on $[0, 1/4]$. -/
theorem stagHunt53_fig2d_strictMono {τ₁ τ₂ : ℝ} (hτ₁ : 0 ≤ τ₁) (hlt : τ₁ < τ₂) (hτ₂ : τ₂ ≤ 1 / 4) :
    stagHuntStationary 5 3 (2 * τ₁) τ₁ < stagHuntStationary 5 3 (2 * τ₂) τ₂ := by
  rw [stagHuntStationary_5_3, stagHuntStationary_5_3]
  have hden₁ : 0 < 5 + 15 * τ₁ - 10 * (2 * τ₁) := by linarith
  have hden₂ : 0 < 5 + 15 * τ₂ - 10 * (2 * τ₂) := by linarith
  rw [div_lt_div_iff₀ hden₁ hden₂]
  nlinarith

/-- On the Figure 2(c) slice $\tau_D = 2\tau, \tau_C = \tau$ ($\tau \ge 0$), the cooperation delay
never reaches the threshold $\tau_C^*(2\tau)$. -/
theorem stagHunt53_fig2c_strictly_below_one {τ : ℝ} (hτ : 0 ≤ τ) :
    τ < stagHuntThreshold (2 * τ) := by
  rw [stagHuntThreshold_def]
  linarith

/-- On the Figure 2(c) slice $\tau_D = 2\tau, \tau_C = \tau$, the unstable threshold strictly
decreases for all $\tau \ge 0$. -/
theorem stagHunt53_fig2c_strictAnti {τ₁ τ₂ : ℝ} (hτ₁ : 0 ≤ τ₁) (hlt : τ₁ < τ₂) :
    stagHuntStationary 5 3 τ₂ (2 * τ₂) < stagHuntStationary 5 3 τ₁ (2 * τ₁) := by
  rw [stagHuntStationary_5_3, stagHuntStationary_5_3]
  have hden₁ : 0 < 5 + 15 * (2 * τ₁) - 10 * τ₁ := by linarith
  have hden₂ : 0 < 5 + 15 * (2 * τ₂) - 10 * τ₂ := by linarith
  rw [div_lt_div_iff₀ hden₂ hden₁]
  nlinarith

/-! ### Phase-Line Instability of $\bar{x}$ and Drift Toward $D$ Above Threshold -/

/-- Exact evaluation of the Stag-hunt $(5, 3)$ stationary quadratic:
$q(x) = (5 + 15\tau_D - 10\tau_C) x - 3(\tau_D + 1)$. -/
theorem stagHunt53_stationaryQuadratic_eq (τC τD x : ℝ) :
    stationaryQuadratic 5 0 3 3 τC τD x =
      (5 + 15 * τD - 10 * τC) * x - 3 * (τD + 1) := by
  rw [stationaryQuadratic_def, stagHunt_alphaCoeff, stagHunt_betaCoeff, stagHunt_gammaCoeff]
  ring

/-- Sign of the stationary quadratic below $\bar{x}_{5,3}$ when $\tau_C < \tau_C^*(\tau_D)$:
$x < \bar{x}_{5,3} \implies q(x) < 0$. -/
theorem stagHunt53_stationaryQuadratic_neg_of_lt {τC τD x : ℝ} (hτD : 0 ≤ τD)
    (hτC : τC < stagHuntThreshold τD) (hx : x < stagHuntStationary 5 3 τC τD) :
    stationaryQuadratic 5 0 3 3 τC τD x < 0 := by
  have hden := stagHunt53_denom_pos hτD (le_of_lt hτC)
  rw [stagHunt53_stationaryQuadratic_eq]
  rw [stagHuntStationary_5_3, lt_div_iff₀ hden] at hx
  linarith

/-- Sign of the stationary quadratic above $\bar{x}_{5,3}$ when $\tau_C < \tau_C^*(\tau_D)$:
$\bar{x}_{5,3} < x \implies q(x) > 0$. -/
theorem stagHunt53_stationaryQuadratic_pos_of_gt {τC τD x : ℝ} (hτD : 0 ≤ τD)
    (hτC : τC < stagHuntThreshold τD) (hx : stagHuntStationary 5 3 τC τD < x) :
    0 < stationaryQuadratic 5 0 3 3 τC τD x := by
  have hden := stagHunt53_denom_pos hτD (le_of_lt hτC)
  rw [stagHunt53_stationaryQuadratic_eq]
  rw [stagHuntStationary_5_3, div_lt_iff₀ hden] at hx
  linarith

/-- Above threshold $\tau_C \ge \tau_C^*(\tau_D)$ (with $\tau_D \ge 0$), the stationary quadratic
is strictly negative on all of $[0, 1)$. -/
theorem stagHunt53_stationaryQuadratic_neg_of_ge_threshold {τC τD x : ℝ} (hτD : 0 ≤ τD)
    (hτC : stagHuntThreshold τD ≤ τC) (hx0 : 0 ≤ x) (hx1 : x < 1) :
    stationaryQuadratic 5 0 3 3 τC τD x < 0 := by
  rw [stagHunt53_stationaryQuadratic_eq]
  rw [stagHuntThreshold_def] at hτC
  have h1 : 5 + 15 * τD - 10 * τC ≤ 3 * (τD + 1) := by linarith
  have hprod : (5 + 15 * τD - 10 * τC) * x ≤ 3 * (τD + 1) * x :=
    mul_le_mul_of_nonneg_right h1 hx0
  have hpos : 0 < 3 * (τD + 1) * (1 - x) := by
    exact mul_pos (by linarith) (by linarith)
  linarith

private lemma stagHunt53_denomC_pos {τC x : ℝ} (hτC : 0 ≤ τC) (hx0 : 0 ≤ x) :
    0 < 1 + τC * (5 - 0) * x + 0 * τC := by
  nlinarith

private lemma stagHunt53_denomD_pos {τD : ℝ} (hτD : 0 ≤ τD) :
    0 < 1 + τD * (3 - 3) * 0 + 3 * τD := by
  linarith

/-- Unconditional lower bound `1 ≤ smallDelayK` for the $(5, 3)$ Stag-hunt game for all
$\tau_C \ge 0$, arbitrary $\tau_D$, and $x \in [0, 1]$, since $c - d = 0$ and
$-(a - b) = -5 < 0$ makes $K = 1 + 5 x(1 - x) \tau_C / (1 + 5\tau_C x) \ge 1$. -/
theorem stagHunt53_smallDelayK_ge_one {τC τD x : ℝ} (hτC : 0 ≤ τC) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    1 ≤ smallDelayK 5 0 3 3 τC τD x := by
  rw [smallDelayK_def]
  have hDC := stagHunt53_denomC_pos hτC hx0
  have hnum : 0 ≤ (5 - 0) * τC := by linarith
  have hdiv : 0 ≤ (5 - 0) * τC / (1 + τC * (5 - 0) * x + 0 * τC) :=
    div_nonneg hnum (le_of_lt hDC)
  have hzero : (3 - 3) * τD / (1 + τD * (3 - 3) * x + 3 * τD) = 0 := by ring
  have hterm : -(5 - 0) * τC / (1 + τC * (5 - 0) * x + 0 * τC) +
      (3 - 3) * τD / (1 + τD * (3 - 3) * x + 3 * τD) ≤ 0 := by
    rw [hzero, add_zero]
    have : -(5 - 0) * τC / (1 + τC * (5 - 0) * x + 0 * τC) =
        -((5 - 0) * τC / (1 + τC * (5 - 0) * x + 0 * τC)) := by ring
    linarith
  have hprod : x * (1 - x) * (-(5 - 0) * τC / (1 + τC * (5 - 0) * x + 0 * τC) +
      (3 - 3) * τD / (1 + τD * (3 - 3) * x + 3 * τD)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hx0 (by linarith)) hterm
  linarith

/-- Unconditional negativity of the reduced $(5, 3)$ Stag-hunt ODE vector field (12) on $(0, 1)$
when $\tau_C \ge (12\tau_D + 2)/10$ and $\tau_D \ge 0$, confirming the phase-line drift toward
the boundary equilibrium $x = 0$ (Section 4.2, line 311). -/
theorem smallDelayRHS_stagHunt53_neg_of_ge_threshold {τC τD x : ℝ} (hτD : 0 ≤ τD)
    (hτC : stagHuntThreshold τD ≤ τC) (hx0 : 0 < x) (hx1 : x < 1) :
    smallDelayRHS 5 0 3 3 τC τD x < 0 := by
  have hτC0 : 0 ≤ τC := by
    rw [stagHuntThreshold_def] at hτC
    linarith
  have hDC := stagHunt53_denomC_pos hτC0 (le_of_lt hx0)
  have hDD : 0 < 1 + τD * (3 - 3) * x + 3 * τD := by
    have := stagHunt53_denomD_pos hτD
    linarith
  have hK : 0 < smallDelayK 5 0 3 3 τC τD x :=
    lt_of_lt_of_le zero_lt_one (stagHunt53_smallDelayK_ge_one hτC0 (le_of_lt hx0) (le_of_lt hx1))
  rw [smallDelayRHS_eq_mul_stationaryQuadratic (ne_of_gt hDC) (ne_of_gt hDD)]
  have hq := stagHunt53_stationaryQuadratic_neg_of_ge_threshold hτD hτC (le_of_lt hx0) hx1
  have hden : 0 < smallDelayK 5 0 3 3 τC τD x *
      (1 + τC * (5 - 0) * x + 0 * τC) * (1 + τD * (3 - 3) * x + 3 * τD) :=
    mul_pos (mul_pos hK hDC) hDD
  have hnum : x * (1 - x) * stationaryQuadratic 5 0 3 3 τC τD x < 0 :=
    mul_neg_of_pos_of_neg (mul_pos hx0 (by linarith)) hq
  exact div_neg_of_neg_of_pos hnum hden

/-! ### Disproofs of Source Discrepancy at `smalldelaysBioPhysMath.tex:311` -/

/-- **Counterexample 1 to `smalldelaysBioPhysMath.tex:311`**: line 311 states *"for $\tau_C = 0$,
the stable interior stationary state increases as $\tau_D$ increases"*. In fact, at $\tau_C = 0$,
$\bar{x}(0, \tau_D) = \frac{3(\tau_D + 1)}{5 + 15\tau_D}$ is strictly **decreasing** for
$\tau_D \ge 0$ (for example, at $\tau_D = 1$, $\bar{x}(0, 1) = 3/10 < 3/5 = \bar{x}(0, 0)$). -/
theorem erratum_stagHunt_tauC_zero_anti :
    ∃ τD₁ τD₂ : ℝ, 0 ≤ τD₁ ∧ τD₁ < τD₂ ∧
      stagHuntStationary 5 3 0 τD₂ < stagHuntStationary 5 3 0 τD₁ := by
  refine ⟨0, 1, le_rfl, by norm_num, ?_⟩
  rw [stagHuntStationary_5_3, stagHuntStationary_5_3]
  norm_num

/-- **Counterexample 2 to `smalldelaysBioPhysMath.tex:311`**: line 311 refers to the Stag-hunt
interior stationary state as *"the stable interior stationary state"*. In fact, for the Stag-hunt
game ($s = 5, h = 3$), even at $\tau_C = 0, \tau_D = 0$, the interior stationary state $\bar{x} =
3/5$ is **unstable**: `smallDelayRHS` (and `GameTheory.replicatorVecField`) is strictly negative
on $(0, 3/5)$ and strictly positive on $(3/5, 1)$, and $(\bar{x}, 1 - \bar{x})$ is not an
evolutionarily stable strategy on `GameTheory.simplexSet (Fin 2)`. -/
theorem erratum_stagHunt_interior_unstable :
    (∀ x ∈ Set.Ioo (0 : ℝ) (3 / 5), smallDelayRHS 5 0 3 3 0 0 x < 0) ∧
    (∀ x ∈ Set.Ioo (3 / 5 : ℝ) 1, 0 < smallDelayRHS 5 0 3 3 0 0 x) ∧
    ¬ GameTheory.IsEvolutionarilyStableOn (GameTheory.simplexSet (Fin 2))
      (fun y z ↦ dotProduct y ((stagHuntMatrix 5 3).mulVec z)) ![3 / 5, 2 / 5] := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    rw [smallDelayRHS_zero_delays, replicatorVecField_payoffMatrix_zero,
      strategyPayoffC_def, strategyPayoffD_def]
    have hpos : 0 < x * (1 - x) := mul_pos hx.1 (by linarith [hx.2])
    have hneg : 5 * x + 0 * (1 - x) - (3 * x + 3 * (1 - x)) < 0 := by linarith [hx.2]
    exact mul_neg_of_pos_of_neg hpos hneg
  · intro x hx
    rw [smallDelayRHS_zero_delays, replicatorVecField_payoffMatrix_zero,
      strategyPayoffC_def, strategyPayoffD_def]
    have hpos1 : 0 < x * (1 - x) := mul_pos (by linarith [hx.1]) (by linarith [hx.2])
    have hpos2 : 0 < 5 * x + 0 * (1 - x) - (3 * x + 3 * (1 - x)) := by linarith [hx.1]
    exact mul_pos hpos1 hpos2
  · intro hess
    have hmem1 : ![(1 : ℝ), 0] ∈ GameTheory.simplexSet (Fin 2) := by
      rw [GameTheory.mem_simplexSet_iff, Fin.forall_fin_two, Fin.sum_univ_two]
      norm_num
    have hne : ![(1 : ℝ), 0] ≠ ![3 / 5, 2 / 5] := by
      intro heq
      have h0 : (![(1 : ℝ), 0] : Fin 2 → ℝ) 0 = (![(3 / 5 : ℝ), 2 / 5] : Fin 2 → ℝ) 0 :=
        congrFun heq 0
      norm_num at h0
    have hagainst := hess.against hmem1 hne
    have hdot1 : dotProduct ![(1 : ℝ), 0] ((stagHuntMatrix 5 3).mulVec ![3 / 5, 2 / 5]) = 3 := by
      rw [stagHuntMatrix_def]
      simp [dotProduct, Fin.sum_univ_two, Matrix.mulVec]
      norm_num
    have hdot2 : dotProduct ![(3 / 5 : ℝ), 2 / 5]
        ((stagHuntMatrix 5 3).mulVec ![3 / 5, 2 / 5]) = 3 := by
      rw [stagHuntMatrix_def]
      simp [dotProduct, Fin.sum_univ_two, Matrix.mulVec]
      norm_num
    have hdot3 : dotProduct ![(1 : ℝ), 0] ((stagHuntMatrix 5 3).mulVec ![(1 : ℝ), 0]) = 5 := by
      rw [stagHuntMatrix_def]
      simp [dotProduct, Fin.sum_univ_two, Matrix.mulVec]
    have hdot4 : dotProduct ![(3 / 5 : ℝ), 2 / 5]
        ((stagHuntMatrix 5 3).mulVec ![(1 : ℝ), 0]) = 21 / 5 := by
      rw [stagHuntMatrix_def]
      simp [dotProduct, Fin.sum_univ_two, Matrix.mulVec]
      norm_num
    rcases hagainst with hlt | ⟨_, hgt⟩
    · linarith
    · linarith

/-- Unconditional negativity of the reduced $(5, 3)$ Stag-hunt ODE vector field (12) on
$(0, \bar{x})$ when $\tau_C, \tau_D \ge 0$ and $\tau_C < \tau_C^*(\tau_D)$, showing repulsion
toward $0$. -/
theorem smallDelayRHS_stagHunt53_neg_of_lt {τC τD x : ℝ} (hτC0 : 0 ≤ τC) (hτD : 0 ≤ τD)
    (hτC : τC < stagHuntThreshold τD) (hx0 : 0 < x)
    (hx_lt : x < stagHuntStationary 5 3 τC τD) :
    smallDelayRHS 5 0 3 3 τC τD x < 0 := by
  have hx_mem := stagHuntStationary53_mem_Ioo hτD hτC
  have hDC := stagHunt53_denomC_pos hτC0 (le_of_lt hx0)
  have hDD : 0 < 1 + τD * (3 - 3) * x + 3 * τD := by
    have := stagHunt53_denomD_pos hτD
    linarith
  have hK : 0 < smallDelayK 5 0 3 3 τC τD x :=
    lt_of_lt_of_le zero_lt_one
      (stagHunt53_smallDelayK_ge_one hτC0 (le_of_lt hx0) (le_of_lt (lt_trans hx_lt hx_mem.2)))
  rw [smallDelayRHS_eq_mul_stationaryQuadratic (ne_of_gt hDC) (ne_of_gt hDD)]
  have hq := stagHunt53_stationaryQuadratic_neg_of_lt hτD hτC hx_lt
  have hden : 0 < smallDelayK 5 0 3 3 τC τD x *
      (1 + τC * (5 - 0) * x + 0 * τC) * (1 + τD * (3 - 3) * x + 3 * τD) :=
    mul_pos (mul_pos hK hDC) hDD
  have hnum : x * (1 - x) * stationaryQuadratic 5 0 3 3 τC τD x < 0 :=
    mul_neg_of_pos_of_neg (mul_pos hx0 (by linarith [hx_mem.2])) hq
  exact div_neg_of_neg_of_pos hnum hden

/-- Unconditional positivity of the reduced $(5, 3)$ Stag-hunt ODE vector field (12) on
$(\bar{x}, 1)$ when $\tau_C, \tau_D \ge 0$ and $\tau_C < \tau_C^*(\tau_D)$, showing repulsion
toward $1$. -/
theorem smallDelayRHS_stagHunt53_pos_of_gt {τC τD x : ℝ} (hτC0 : 0 ≤ τC) (hτD : 0 ≤ τD)
    (hτC : τC < stagHuntThreshold τD) (hx1 : x < 1)
    (hx_gt : stagHuntStationary 5 3 τC τD < x) :
    0 < smallDelayRHS 5 0 3 3 τC τD x := by
  have hx_mem := stagHuntStationary53_mem_Ioo hτD hτC
  have hx0 : 0 < x := lt_trans hx_mem.1 hx_gt
  have hDC := stagHunt53_denomC_pos hτC0 (le_of_lt hx0)
  have hDD : 0 < 1 + τD * (3 - 3) * x + 3 * τD := by
    have := stagHunt53_denomD_pos hτD
    linarith
  have hK : 0 < smallDelayK 5 0 3 3 τC τD x :=
    lt_of_lt_of_le zero_lt_one (stagHunt53_smallDelayK_ge_one hτC0 (le_of_lt hx0) (le_of_lt hx1))
  rw [smallDelayRHS_eq_mul_stationaryQuadratic (ne_of_gt hDC) (ne_of_gt hDD)]
  have hq := stagHunt53_stationaryQuadratic_pos_of_gt hτD hτC hx_gt
  have h1x : 0 < 1 - x := by linarith
  positivity

/-- Concrete small-delay witness for `smallDelayK ≥ 1` and an exact interior equilibrium of the
$(5, 3)$ Stag-hunt ODE (12): at $\tau_C = 1/10 < 0.2, \tau_D = 0$, $\bar{x} = 3/4 \in (0, 1)$,
`1 ≤ smallDelayK`, and `smallDelayRHS = 0`. -/
theorem stagHunt53_interior_equilibrium_witness :
    ∃ (τC τD x : ℝ), 0 ≤ τC ∧ 0 ≤ τD ∧ τC < stagHuntThreshold τD ∧
      x ∈ Set.Ioo (0 : ℝ) 1 ∧
      1 ≤ smallDelayK 5 0 3 3 τC τD x ∧
      smallDelayRHS 5 0 3 3 τC τD x = 0 := by
  refine ⟨1 / 10, 0, 3 / 4, by norm_num, le_rfl, ?_, ?_, ?_, ?_⟩
  · rw [stagHuntThreshold_def]; norm_num
  · constructor <;> norm_num
  · exact stagHunt53_smallDelayK_ge_one (by norm_num) (by norm_num) (by norm_num)
  · have hDC : (1 + (1 / 10 : ℝ) * (5 - 0) * (3 / 4) + 0 * (1 / 10)) ≠ 0 := by norm_num
    have hDD : (1 + (0 : ℝ) * (3 - 3) * (3 / 4) + 3 * 0) ≠ 0 := by norm_num
    have hK : smallDelayK 5 0 3 3 (1 / 10) 0 (3 / 4) ≠ 0 := by
      have := stagHunt53_smallDelayK_ge_one (τC := 1 / 10) (τD := 0) (x := 3 / 4)
        (by norm_num) (by norm_num) (by norm_num)
      linarith
    rw [smallDelayRHS_eq_zero_iff_stationaryQuadratic (by norm_num) (by norm_num) hDC hDD hK,
      stagHunt53_stationaryQuadratic_eq]
    norm_num

end Papers.arxiv_2303_08200
