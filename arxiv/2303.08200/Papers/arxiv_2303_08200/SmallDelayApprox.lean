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

public import Papers.arxiv_2303_08200.DelayReplicator
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp

/-!
# Small Time Delay Approximation and Stationary State Equation

This module formalizes Section 3 of Jacek Miękisz, Javad Mohamadichamgavi,
and Raffi Vardanyan, *"Small time delay approximation in replicator dynamics"*
(`arXiv:2303.08200v1`):

- **Eliminating delayed terms into frequency derivative**: Equation (6),
  rewriting the exact DDE (3) via the population derivatives (4).
- **First-order Taylor expansion in $\tau_C, \tau_D$**: exact first-order expansion of
  $p_i(t - \tau_i) U_i(x(t - \tau_i))$ with explicit $O(\tau_i^2)$ remainder estimates when $p_i$
  and $x$ are $C^2$, together with Equations (7)–(11).
- **Reduced small-delay replicator ODE (Equation 12)**: `smallDelayK` and `smallDelayRHS`,
  proving the algebraic reduction from Equations (6), (10), and (11) to Equation (12).
- **Stationary-state quadratic equation (Equations 13–14)**: `alphaCoeff`, `betaCoeff`,
  `gammaCoeff`, `discriminant`, `stationaryQuadratic`, `stationaryRootPlus`,
  `stationaryRootMinus`, proof that `smallDelayRHS = 0` at interior points reduces to
  $\alpha x^2 + \beta x + \gamma = 0$, solution formulas, collapse to $\bar{x} = (b - d)/(b - d
  + c - a)$ when $\tau_C = \tau_D$,
  and continuous dependence of interior simple roots on $(\tau_C, \tau_D)$.

## Main declarations

- `Papers.arxiv_2303_08200.freqDeriv_eq_of_dde`: Equation (6).
- `Papers.arxiv_2303_08200.taylorFirstOrder_strategyProduct`: first-order Taylor expansion of
  $p_i(t - \tau_i) U_i(t - \tau_i)$ with explicit $O(\tau_i^2)$ remainder.
- `Papers.arxiv_2303_08200.solve_smallDelayPopDerivC`,
  `Papers.arxiv_2303_08200.solve_smallDelayPopDerivD`: Equations (10)–(11).
- `Papers.arxiv_2303_08200.smallDelayK`, `Papers.arxiv_2303_08200.smallDelayRHS`,
  `Papers.arxiv_2303_08200.solve_smallDelayFreqODE`: Equation (12).
- `Papers.arxiv_2303_08200.alphaCoeff`, `Papers.arxiv_2303_08200.betaCoeff`,
  `Papers.arxiv_2303_08200.gammaCoeff`, `Papers.arxiv_2303_08200.stationaryQuadratic`,
  `Papers.arxiv_2303_08200.smallDelayRHS_eq_zero_iff_stationaryQuadratic`: Equation (13).
- `Papers.arxiv_2303_08200.stationaryQuadratic_eq_zero_iff_root`,
  `Papers.arxiv_2303_08200.stationaryQuadratic_equalDelays_iff`,
  `Papers.arxiv_2303_08200.continuousAt_stationaryRootPlus`: Equation (14), equal-delay
  collapse, and continuous dependence on $(\tau_C, \tau_D)$.

## Source correspondence

- `smalldelaysBioPhysMath.tex` lines 146–224.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2303_08200

open Filter Topology

/-! ### Equation (6) and First-Order Taylor Expansion (Equations 7–11) -/

/-- **Equation (6)**: substituting the population DDEs (4) into Equation (3)
expresses $\frac{dx}{dt}$ as $\frac{1}{p(t)} \bigl[\frac{dp_C}{dt}(1 - x(t)) -
\frac{dp_D}{dt} x(t)\bigr]$. -/
theorem freqDeriv_eq_of_dde {a b c d τC τD : ℝ} {pC pD x : ℝ → ℝ} {t : ℝ}
    (hp : pC t + pD t ≠ 0) (hx : x t = pC t / (pC t + pD t))
    {dpC dpD dx : ℝ}
    (hdpC : dpC = -pC t + pC (t - τC) * strategyPayoffC a b (x (t - τC)))
    (hdpD : dpD = -pD t + pD (t - τD) * strategyPayoffD c d (x (t - τD)))
    (hdx : dx =
      (pC (t - τC) * strategyPayoffC a b (x (t - τC)) * (1 - x t) -
        pD (t - τD) * strategyPayoffD c d (x (t - τD)) * x t) / (pC t + pD t)) :
    dx = (1 / (pC t + pD t)) * (dpC * (1 - x t) - dpD * x t) := by
  have h1x : 1 - x t = pD t / (pC t + pD t) := by
    rw [hx, one_sub_div hp]
    ring
  rw [hdx, hdpC, hdpD, h1x, hx]
  field_simp [hp]
  ring

/-- Distance bound inside an unordered closed interval `[t - τ, t]`. -/
private lemma abs_sub_le_of_mem_uIcc {t τ ξ : ℝ} (hξ : ξ ∈ Set.uIcc (t - τ) t) :
    |t - ξ| ≤ |τ| := by
  rcases hξ with ⟨h1, h2⟩
  rcases le_total (t - τ) t with hle | hle
  · rw [min_eq_left hle] at h1
    rw [max_eq_right hle] at h2
    have hτ : 0 ≤ τ := by linarith
    rw [abs_of_nonneg (by linarith), abs_of_nonneg hτ]
    linarith
  · rw [min_eq_right hle] at h1
    rw [max_eq_left hle] at h2
    have hτ : τ ≤ 0 := by linarith
    rw [abs_of_nonpos (by linarith), abs_of_nonpos hτ]
    linarith

/-- Mean-value first-order Taylor expansion for a differentiable function $f$ on an interval:
there exists $\xi$ between $t - \tau$ and $t$ with
$f(t - \tau) = f(t) - \tau f'(t) + \tau (f'(t) - f'(\xi))$. -/
private lemma taylor_first_order_of_deriv {f : ℝ → ℝ} {t τ : ℝ}
    (hf : Differentiable ℝ f) :
    ∃ ξ ∈ Set.uIcc (t - τ) t, f (t - τ) = f t - τ * deriv f t + τ * (deriv f t - deriv f ξ) := by
  rcases eq_or_ne τ 0 with rfl | hτ
  · refine ⟨t, Set.right_mem_uIcc, by simp⟩
  · have hmvt : ∃ ξ ∈ Set.Ioo (min (t - τ) t) (max (t - τ) t),
        deriv f ξ = (f t - f (t - τ)) / (t - (t - τ)) := by
      rcases lt_trichotomy τ 0 with hneg | rfl | hpos
      · have hlt : t < t - τ := by linarith
        have := exists_deriv_eq_slope f hlt (hf.continuous.continuousOn) (hf.differentiableOn)
        obtain ⟨ξ, hξ, hs⟩ := this
        refine ⟨ξ, ?_, ?_⟩
        · rw [min_eq_right (le_of_lt hlt), max_eq_left (le_of_lt hlt)]
          exact hξ
        · have hsub1 : f (t - τ) - f t = -(f t - f (t - τ)) := by ring
          have hsub2 : t - τ - t = -(t - (t - τ)) := by ring
          rw [hs, hsub1, hsub2, neg_div_neg_eq]
      · exact absurd rfl hτ
      · have hlt : t - τ < t := by linarith
        have := exists_deriv_eq_slope f hlt (hf.continuous.continuousOn) (hf.differentiableOn)
        obtain ⟨ξ, hξ, hs⟩ := this
        refine ⟨ξ, ?_, hs⟩
        rw [min_eq_left (le_of_lt hlt), max_eq_right (le_of_lt hlt)]
        exact hξ
    obtain ⟨ξ, hξ, hslope⟩ := hmvt
    refine ⟨ξ, Set.Ioo_subset_Icc_self hξ, ?_⟩
    have hsub : t - (t - τ) = τ := by ring
    rw [hsub, eq_div_iff hτ] at hslope
    linarith

private lemma deriv_sub_approx_exists {f : ℝ → ℝ} {t τ : ℝ} (hf : Differentiable ℝ f) :
    ∃ r : ℝ, (∃ ξ ∈ Set.uIcc (t - τ) t, r = deriv f t - deriv f ξ) ∧
      f (t - τ) - f t = -τ * deriv f t + τ * r := by
  obtain ⟨ξ, hξ, hfeq⟩ := taylor_first_order_of_deriv (f := f) (t := t) (τ := τ) hf
  exact ⟨deriv f t - deriv f ξ, ⟨ξ, hξ, rfl⟩, by linarith⟩

/-- **Quantitative first-order Taylor expansion for $p_i(t - \tau) U_i(t - \tau)$**:
if $p_i$ and $U_i$ are differentiable with derivatives bounded by $M_p, M_U$ and
Lipschitz-continuous derivatives (constants $L_p, L_U$) on $[t - |\tau|, t + |\tau|]$, then
$$p_i(t - \tau) U_i(t - \tau) = p_i(t) U_i(t) - \tau \bigl(p_i'(t) U_i(t) + p_i(t) U_i'(t)\bigr)
+ R(\tau)$$
with explicit quadratic error bound
$|R(\tau)| \le (|U_i(t)| L_p + |p_i(t)| L_U + (M_p + L_p |\tau|) M_U) \tau^2$. -/
theorem taylorFirstOrder_strategyProduct {p U : ℝ → ℝ} {t τ : ℝ}
    (hp : Differentiable ℝ p) (hU : Differentiable ℝ U)
    {Mp MU Lp LU : ℝ} (hMp : 0 ≤ Mp) (hLp : 0 ≤ Lp) (hLU : 0 ≤ LU)
    (hbd_p : ∀ ξ ∈ Set.uIcc (t - τ) t, |deriv p ξ| ≤ Mp)
    (hbd_U : ∀ ξ ∈ Set.uIcc (t - τ) t, |deriv U ξ| ≤ MU)
    (hlip_p : ∀ ξ ∈ Set.uIcc (t - τ) t, |deriv p t - deriv p ξ| ≤ Lp * |t - ξ|)
    (hlip_U : ∀ ξ ∈ Set.uIcc (t - τ) t, |deriv U t - deriv U ξ| ≤ LU * |t - ξ|) :
    |p (t - τ) * U (t - τ) -
        (p t * U t - τ * (deriv p t * U t + p t * deriv U t))| ≤
      (|U t| * Lp + |p t| * LU + Mp * MU + Lp * |τ| * MU) * τ ^ 2 := by
  obtain ⟨rp, ⟨ξp, hξp, hrp_eq⟩, hp_rem⟩ := deriv_sub_approx_exists (f := p) (t := t) (τ := τ) hp
  obtain ⟨rU, ⟨ξU, hξU, hrU_eq⟩, hU_rem⟩ := deriv_sub_approx_exists (f := U) (t := t) (τ := τ) hU
  have hdist_p : |t - ξp| ≤ |τ| := abs_sub_le_of_mem_uIcc hξp
  have hdist_U : |t - ξU| ≤ |τ| := abs_sub_le_of_mem_uIcc hξU
  have hrp : |rp| ≤ Lp * |τ| := by
    rw [hrp_eq]
    exact (hlip_p ξp hξp).trans (mul_le_mul_of_nonneg_left hdist_p hLp)
  have hrU : |rU| ≤ LU * |τ| := by
    rw [hrU_eq]
    exact (hlip_U ξU hξU).trans (mul_le_mul_of_nonneg_left hdist_U hLU)
  have hdiff_id : p (t - τ) * U (t - τ) -
      (p t * U t - τ * (deriv p t * U t + p t * deriv U t)) =
      τ * rp * U t + p t * (τ * rU) + (p (t - τ) - p t) * (U (t - τ) - U t) := by
    calc
      p (t - τ) * U (t - τ) - (p t * U t - τ * (deriv p t * U t + p t * deriv U t))
        = (p (t - τ) - p t) * U t + p t * (U (t - τ) - U t) +
            (p (t - τ) - p t) * (U (t - τ) - U t) +
            τ * (deriv p t * U t + p t * deriv U t) := by ring
      _ = (-τ * deriv p t + τ * rp) * U t + p t * (-τ * deriv U t + τ * rU) +
            (p (t - τ) - p t) * (U (t - τ) - U t) +
            τ * (deriv p t * U t + p t * deriv U t) := by rw [hp_rem, hU_rem]
      _ = τ * rp * U t + p t * (τ * rU) + (p (t - τ) - p t) * (U (t - τ) - U t) := by ring
  have hp_diff_bd : |p (t - τ) - p t| ≤ (Mp + Lp * |τ|) * |τ| := by
    have h1 : |p (t - τ) - p t| ≤ |τ| * |deriv p t| + |τ| * |rp| := by
      rw [hp_rem]
      calc
        |-τ * deriv p t + τ * rp| ≤ |-τ * deriv p t| + |τ * rp| := abs_add_le _ _
        _ = |τ| * |deriv p t| + |τ| * |rp| := by rw [abs_mul, abs_neg, abs_mul]
    have hdt : |deriv p t| ≤ Mp := hbd_p t Set.right_mem_uIcc
    calc
      |p (t - τ) - p t| ≤ |τ| * |deriv p t| + |τ| * |rp| := h1
      _ ≤ |τ| * Mp + |τ| * (Lp * |τ|) := add_le_add
          (mul_le_mul_of_nonneg_left hdt (abs_nonneg τ))
          (mul_le_mul_of_nonneg_left hrp (abs_nonneg τ))
      _ = (Mp + Lp * |τ|) * |τ| := by ring
  have hU_diff_bd : |U (t - τ) - U t| ≤ MU * |τ| := by
    have hU_mvt : ∃ η ∈ Set.uIcc (t - τ) t, U (t - τ) - U t = -τ * deriv U η := by
      rcases eq_or_ne τ 0 with rfl | hτ
      · exact ⟨t, Set.right_mem_uIcc, by simp⟩
      · rcases lt_trichotomy τ 0 with hneg | rfl | hpos
        · have hlt : t < t - τ := by linarith
          obtain ⟨η, hη, hs⟩ := exists_deriv_eq_slope U hlt hU.continuous.continuousOn
            hU.differentiableOn
          refine ⟨η, Set.Ioo_subset_Icc_self ?_, ?_⟩
          · change η ∈ Set.Ioo (min (t - τ) t) (max (t - τ) t)
            rw [min_eq_right (le_of_lt hlt), max_eq_left (le_of_lt hlt)]
            exact hη
          · have hsub : t - τ - t = -τ := by ring
            rw [hsub, eq_div_iff (by linarith)] at hs
            linarith
        · exact absurd rfl hτ
        · have hlt : t - τ < t := by linarith
          obtain ⟨η, hη, hs⟩ := exists_deriv_eq_slope U hlt hU.continuous.continuousOn
            hU.differentiableOn
          refine ⟨η, Set.Ioo_subset_Icc_self ?_, ?_⟩
          · change η ∈ Set.Ioo (min (t - τ) t) (max (t - τ) t)
            rw [min_eq_left (le_of_lt hlt), max_eq_right (le_of_lt hlt)]
            exact hη
          · have hsub : t - (t - τ) = τ := by ring
            rw [hsub, eq_div_iff hτ] at hs
            linarith
    obtain ⟨η, hη, hUη⟩ := hU_mvt
    rw [hUη, abs_mul, abs_neg]
    calc
      |τ| * |deriv U η| ≤ |τ| * MU := mul_le_mul_of_nonneg_left (hbd_U η hη) (abs_nonneg τ)
      _ = MU * |τ| := by ring
  rw [hdiff_id]
  have htri : |τ * rp * U t + p t * (τ * rU) + (p (t - τ) - p t) * (U (t - τ) - U t)| ≤
      (|τ * rp * U t| + |p t * (τ * rU)|) + |p (t - τ) - p t| * |U (t - τ) - U t| := by
    have h1 : |τ * rp * U t + p t * (τ * rU) + (p (t - τ) - p t) * (U (t - τ) - U t)| ≤
        |τ * rp * U t + p t * (τ * rU)| + |(p (t - τ) - p t) * (U (t - τ) - U t)| :=
      abs_add_le _ _
    have h2 : |τ * rp * U t + p t * (τ * rU)| ≤ |τ * rp * U t| + |p t * (τ * rU)| :=
      abs_add_le _ _
    have h3 : |(p (t - τ) - p t) * (U (t - τ) - U t)| =
        |p (t - τ) - p t| * |U (t - τ) - U t| := abs_mul _ _
    linarith
  calc
    |τ * rp * U t + p t * (τ * rU) + (p (t - τ) - p t) * (U (t - τ) - U t)|
      ≤ (|τ * rp * U t| + |p t * (τ * rU)|) + |p (t - τ) - p t| * |U (t - τ) - U t| := htri
    _ = |U t| * (|τ| * |rp|) + |p t| * (|τ| * |rU|) +
          |p (t - τ) - p t| * |U (t - τ) - U t| := by
        simp only [abs_mul]
        ring
    _ ≤ |U t| * (|τ| * (Lp * |τ|)) + |p t| * (|τ| * (LU * |τ|)) +
          ((Mp + Lp * |τ|) * |τ|) * (MU * |τ|) := by
        refine add_le_add (add_le_add ?_ ?_) ?_
        · exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hrp (abs_nonneg τ)) (abs_nonneg _)
        · exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hrU (abs_nonneg τ)) (abs_nonneg _)
        · exact mul_le_mul hp_diff_bd hU_diff_bd (abs_nonneg _)
            (mul_nonneg (add_nonneg hMp (mul_nonneg hLp (abs_nonneg τ))) (abs_nonneg τ))
    _ = (|U t| * Lp + |p t| * LU + Mp * MU + Lp * |τ| * MU) * τ ^ 2 := by
        have hsq : |τ| * |τ| = τ ^ 2 := by rw [← sq, sq_abs]
        calc
          |U t| * (|τ| * (Lp * |τ|)) + |p t| * (|τ| * (LU * |τ|)) +
              (Mp + Lp * |τ|) * |τ| * (MU * |τ|)
            = (|U t| * Lp + |p t| * LU + Mp * MU + Lp * |τ| * MU) * (|τ| * |τ|) := by ring
          _ = (|U t| * Lp + |p t| * LU + Mp * MU + Lp * |τ| * MU) * τ ^ 2 := by rw [hsq]

/-- Expanding Equation (7) for $i = C$ yields Equation (8),
and solving for $\frac{dp_C}{dt}$ yields **Equation (10)**. -/
theorem solve_smallDelayPopDerivC {a b τC p pC x dpC dx : ℝ}
    (hpC : pC = p * x) (hden : 1 + τC * (a - b) * x + b * τC ≠ 0)
    (heq8 : dpC = -pC + (a - b) * x * pC + b * pC -
      τC * (dpC * ((a - b) * x + b) + (a - b) * pC * dx)) :
    dpC = p * x * ((-1 + b + (a - b) * x - (a - b) * τC * dx) /
      (1 + τC * (a - b) * x + b * τC)) := by
  have hlin : dpC * (1 + τC * (a - b) * x + b * τC) =
      p * x * (-1 + b + (a - b) * x - (a - b) * τC * dx) := by
    rw [← hpC]
    linarith
  rw [mul_div_assoc', eq_div_iff hden]
  exact hlin

/-- Expanding Equation (7) for $i = D$ yields Equation (9),
and solving for $\frac{dp_D}{dt}$ yields **Equation (11)**. -/
theorem solve_smallDelayPopDerivD {c d τD p pD x dpD dx : ℝ}
    (hpD : pD = p * (1 - x)) (hden : 1 + τD * (c - d) * x + d * τD ≠ 0)
    (heq9 : dpD = -pD + (c - d) * x * pD + d * pD -
      τD * (dpD * ((c - d) * x + d) + (c - d) * pD * dx)) :
    dpD = p * (1 - x) * ((-1 + d + (c - d) * x - (c - d) * τD * dx) /
      (1 + τD * (c - d) * x + d * τD)) := by
  have hlin : dpD * (1 + τD * (c - d) * x + d * τD) =
      p * (1 - x) * (-1 + d + (c - d) * x - (c - d) * τD * dx) := by
    rw [← hpD]
    linarith
  rw [mul_div_assoc', eq_div_iff hden]
  exact hlin

/-! ### Reduced Small-Delay Replicator ODE (Equation 12) -/

/-- The denominator factor $K(x)$ in Equation (12):
$$K(x) = 1 - x(1 - x) \left[\frac{-(a - b)\tau_C}{1 + \tau_C (a - b) x + b \tau_C} +
\frac{(c - d)\tau_D}{1 + \tau_D (c - d) x + d \tau_D}\right].$$ -/
noncomputable def smallDelayK (a b c d τC τD x : ℝ) : ℝ :=
  1 - x * (1 - x) *
    (-(a - b) * τC / (1 + τC * (a - b) * x + b * τC) +
      (c - d) * τD / (1 + τD * (c - d) * x + d * τD))

/-- Definitional unfolding of `smallDelayK`. -/
theorem smallDelayK_def (a b c d τC τD x : ℝ) :
    smallDelayK a b c d τC τD x =
      1 - x * (1 - x) *
        (-(a - b) * τC / (1 + τC * (a - b) * x + b * τC) +
          (c - d) * τD / (1 + τD * (c - d) * x + d * τD)) := rfl

/-- The right-hand side vector field of the reduced small-delay replicator ODE (Equation 12):
$$\frac{dx}{dt} = \frac{x(1 - x)}{K(x)} \left[\frac{-1 + b + (a - b)x}{1 + \tau_C(a - b)x +
b\tau_C} - \frac{-1 + d + (c - d)x}{1 + \tau_D(c - d)x + d\tau_D}\right].$$ -/
noncomputable def smallDelayRHS (a b c d τC τD x : ℝ) : ℝ :=
  (x * (1 - x) / smallDelayK a b c d τC τD x) *
    ((-1 + b + (a - b) * x) / (1 + τC * (a - b) * x + b * τC) -
      (-1 + d + (c - d) * x) / (1 + τD * (c - d) * x + d * τD))

/-- Definitional unfolding of `smallDelayRHS`. -/
theorem smallDelayRHS_def (a b c d τC τD x : ℝ) :
    smallDelayRHS a b c d τC τD x =
      (x * (1 - x) / smallDelayK a b c d τC τD x) *
        ((-1 + b + (a - b) * x) / (1 + τC * (a - b) * x + b * τC) -
          (-1 + d + (c - d) * x) / (1 + τD * (c - d) * x + d * τD)) := rfl

/-- **Equation (12)**: inserting Equations (10) and (11) into Equation (6) and
solving for $\frac{dx}{dt}$ yields `dx = smallDelayRHS a b c d τC τD x`. -/
theorem solve_smallDelayFreqODE {a b c d τC τD p x dpC dpD dx : ℝ}
    (hp : p ≠ 0)
    (hDC : 1 + τC * (a - b) * x + b * τC ≠ 0)
    (hDD : 1 + τD * (c - d) * x + d * τD ≠ 0)
    (hK : smallDelayK a b c d τC τD x ≠ 0)
    (heq6 : dx = (1 / p) * (dpC * (1 - x) - dpD * x))
    (heq10 : dpC = p * x * ((-1 + b + (a - b) * x - (a - b) * τC * dx) /
      (1 + τC * (a - b) * x + b * τC)))
    (heq11 : dpD = p * (1 - x) * ((-1 + d + (c - d) * x - (c - d) * τD * dx) /
      (1 + τD * (c - d) * x + d * τD))) :
    dx = smallDelayRHS a b c d τC τD x := by
  rw [smallDelayRHS_def]
  have hDC' : 1 + τC * (a - b) * x + b * τC ≠ 0 := hDC
  have hDD' : 1 + τD * (c - d) * x + d * τD ≠ 0 := hDD
  have hK_eq : dx * smallDelayK a b c d τC τD x =
      x * (1 - x) *
        ((-1 + b + (a - b) * x) / (1 + τC * (a - b) * x + b * τC) -
          (-1 + d + (c - d) * x) / (1 + τD * (c - d) * x + d * τD)) := by
    rw [smallDelayK_def]
    calc
      dx * (1 - x * (1 - x) *
          (-(a - b) * τC / (1 + τC * (a - b) * x + b * τC) +
            (c - d) * τD / (1 + τD * (c - d) * x + d * τD)))
        = dx + x * (1 - x) *
            ((a - b) * τC * dx / (1 + τC * (a - b) * x + b * τC) -
              (c - d) * τD * dx / (1 + τD * (c - d) * x + d * τD)) := by ring
      _ = (1 / p) * (dpC * (1 - x) - dpD * x) + x * (1 - x) *
            ((a - b) * τC * dx / (1 + τC * (a - b) * x + b * τC) -
              (c - d) * τD * dx / (1 + τD * (c - d) * x + d * τD)) := by rw [← heq6]
      _ = x * (1 - x) *
            ((-1 + b + (a - b) * x) / (1 + τC * (a - b) * x + b * τC) -
              (-1 + d + (c - d) * x) / (1 + τD * (c - d) * x + d * τD)) := by
          rw [heq10, heq11]
          field_simp [hp, hDC', hDD']
          ring
  rw [div_mul_eq_mul_div, eq_div_iff hK]
  exact hK_eq

/-- When $\tau_C = \tau_D = 0$, the reduced ODE (12) reduces exactly to the standard
delay-free replicator ODE $x(1 - x)(U_C(x) - U_D(x))$. -/
theorem smallDelayRHS_zero_delays (a b c d x : ℝ) :
    smallDelayRHS a b c d 0 0 x =
      GameTheory.replicatorVecField (payoffMatrix a b c d) ![x, 1 - x] 0 := by
  rw [smallDelayRHS_def, smallDelayK_def, replicatorVecField_payoffMatrix_zero,
    strategyPayoffC_def, strategyPayoffD_def]
  simp only [zero_mul, mul_zero, add_zero, sub_zero, div_one]
  ring

/-! ### Stationary Quadratic Equation (Equations 13–14) and Continuity -/

/-- Quadratic coefficient $\alpha = (\tau_D - \tau_C)(a - b)(c - d)$ in Equation (13). -/
noncomputable def alphaCoeff (a b c d τC τD : ℝ) : ℝ :=
  (τD - τC) * (a - b) * (c - d)

/-- Definitional unfolding of `alphaCoeff`. -/
theorem alphaCoeff_def (a b c d τC τD : ℝ) :
    alphaCoeff a b c d τC τD = (τD - τC) * (a - b) * (c - d) := rfl

/-- Linear coefficient $\beta$ in Equation (13):
$$\beta = \tau_D[(a - b)d + (b - 1)(c - d)] + \tau_C[(d - c)b - (d - 1)(a - b)] +
a - b - c + d.$$ -/
noncomputable def betaCoeff (a b c d τC τD : ℝ) : ℝ :=
  τD * ((a - b) * d + (b - 1) * (c - d)) +
    τC * ((d - c) * b - (d - 1) * (a - b)) + a - b - c + d

/-- Definitional unfolding of `betaCoeff`. -/
theorem betaCoeff_def (a b c d τC τD : ℝ) :
    betaCoeff a b c d τC τD =
      τD * ((a - b) * d + (b - 1) * (c - d)) +
        τC * ((d - c) * b - (d - 1) * (a - b)) + a - b - c + d := rfl

/-- Constant coefficient $\gamma = \tau_D d (b - 1) + \tau_C b (1 - d) + b - d$ in Equation (13).
-/
noncomputable def gammaCoeff (b d τC τD : ℝ) : ℝ :=
  τD * d * (b - 1) + τC * b * (1 - d) + b - d

/-- Definitional unfolding of `gammaCoeff`. -/
theorem gammaCoeff_def (b d τC τD : ℝ) :
    gammaCoeff b d τC τD = τD * d * (b - 1) + τC * b * (1 - d) + b - d := rfl

/-- The stationary quadratic polynomial $\alpha x^2 + \beta x + \gamma$ of Equation (13). -/
noncomputable def stationaryQuadratic (a b c d τC τD x : ℝ) : ℝ :=
  alphaCoeff a b c d τC τD * x ^ 2 + betaCoeff a b c d τC τD * x + gammaCoeff b d τC τD

/-- Definitional unfolding of `stationaryQuadratic`. -/
theorem stationaryQuadratic_def (a b c d τC τD x : ℝ) :
    stationaryQuadratic a b c d τC τD x =
      alphaCoeff a b c d τC τD * x ^ 2 + betaCoeff a b c d τC τD * x + gammaCoeff b d τC τD := rfl

/-- Key algebraic identity: the cross-multiplied numerator of the bracket in Equation (12)
equals `stationaryQuadratic a b c d τC τD x`. -/
theorem bracket_cross_eq_stationaryQuadratic (a b c d τC τD x : ℝ) :
    (-1 + b + (a - b) * x) * (1 + τD * (c - d) * x + d * τD) -
      (-1 + d + (c - d) * x) * (1 + τC * (a - b) * x + b * τC) =
      stationaryQuadratic a b c d τC τD x := by
  rw [stationaryQuadratic_def, alphaCoeff_def, betaCoeff_def, gammaCoeff_def]
  ring

/-- Exact factorization of `smallDelayRHS a b c d τC τD x` in terms of
`stationaryQuadratic a b c d τC τD x`. -/
theorem smallDelayRHS_eq_mul_stationaryQuadratic {a b c d τC τD x : ℝ}
    (hDC : 1 + τC * (a - b) * x + b * τC ≠ 0)
    (hDD : 1 + τD * (c - d) * x + d * τD ≠ 0) :
    smallDelayRHS a b c d τC τD x =
      x * (1 - x) * stationaryQuadratic a b c d τC τD x /
        (smallDelayK a b c d τC τD x *
          (1 + τC * (a - b) * x + b * τC) *
          (1 + τD * (c - d) * x + d * τD)) := by
  rw [smallDelayRHS_def, div_sub_div _ _ hDC hDD, ← bracket_cross_eq_stationaryQuadratic]
  rw [div_mul_div_comm, mul_assoc (smallDelayK a b c d τC τD x),
    mul_comm (1 + τC * (a - b) * x + b * τC) (-1 + d + (c - d) * x)]

/-- **Equation (13)**: an interior state $x \in (0, 1)$ (or $x \ne 0, 1$)
with nonvanishing denominators is a stationary state of the small-delay ODE (12) if and only if
$\alpha x^2 + \beta x + \gamma = 0$. -/
theorem smallDelayRHS_eq_zero_iff_stationaryQuadratic {a b c d τC τD x : ℝ}
    (hx0 : x ≠ 0) (hx1 : x ≠ 1)
    (hDC : 1 + τC * (a - b) * x + b * τC ≠ 0)
    (hDD : 1 + τD * (c - d) * x + d * τD ≠ 0)
    (hK : smallDelayK a b c d τC τD x ≠ 0) :
    smallDelayRHS a b c d τC τD x = 0 ↔ stationaryQuadratic a b c d τC τD x = 0 := by
  rw [smallDelayRHS_eq_mul_stationaryQuadratic hDC hDD]
  have hden : smallDelayK a b c d τC τD x *
      (1 + τC * (a - b) * x + b * τC) *
      (1 + τD * (c - d) * x + d * τD) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hK hDC) hDD
  have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr hx1.symm
  rw [div_eq_zero_iff, or_iff_left hden, mul_eq_zero, mul_eq_zero]
  simp [hx0, h1x]

/-- Discriminant $\Delta = \beta^2 - 4\alpha\gamma$ of the stationary quadratic (13). -/
noncomputable def discriminant (a b c d τC τD : ℝ) : ℝ :=
  betaCoeff a b c d τC τD ^ 2 - 4 * alphaCoeff a b c d τC τD * gammaCoeff b d τC τD

/-- Definitional unfolding of `discriminant`. -/
theorem discriminant_def (a b c d τC τD : ℝ) :
    discriminant a b c d τC τD =
      betaCoeff a b c d τC τD ^ 2 - 4 * alphaCoeff a b c d τC τD * gammaCoeff b d τC τD := rfl

/-- The `$+$` branch of Equation (14):
$\bar{x}_+ = \frac{-\beta + \sqrt{\beta^2 - 4\alpha\gamma}}{2\alpha}$. -/
noncomputable def stationaryRootPlus (a b c d τC τD : ℝ) : ℝ :=
  (-betaCoeff a b c d τC τD + Real.sqrt (discriminant a b c d τC τD)) /
    (2 * alphaCoeff a b c d τC τD)

/-- Definitional unfolding of `stationaryRootPlus`. -/
theorem stationaryRootPlus_def (a b c d τC τD : ℝ) :
    stationaryRootPlus a b c d τC τD =
      (-betaCoeff a b c d τC τD + Real.sqrt (discriminant a b c d τC τD)) /
        (2 * alphaCoeff a b c d τC τD) := rfl

/-- The `$-$` branch of Equation (14):
$\bar{x}_- = \frac{-\beta - \sqrt{\beta^2 - 4\alpha\gamma}}{2\alpha}$. -/
noncomputable def stationaryRootMinus (a b c d τC τD : ℝ) : ℝ :=
  (-betaCoeff a b c d τC τD - Real.sqrt (discriminant a b c d τC τD)) /
    (2 * alphaCoeff a b c d τC τD)

/-- Definitional unfolding of `stationaryRootMinus`. -/
theorem stationaryRootMinus_def (a b c d τC τD : ℝ) :
    stationaryRootMinus a b c d τC τD =
      (-betaCoeff a b c d τC τD - Real.sqrt (discriminant a b c d τC τD)) /
        (2 * alphaCoeff a b c d τC τD) := rfl

private lemma sq_sqrt_discriminant {a b c d τC τD : ℝ}
    (hΔ : 0 ≤ discriminant a b c d τC τD) :
    Real.sqrt (discriminant a b c d τC τD) ^ 2 =
      betaCoeff a b c d τC τD ^ 2 -
        4 * alphaCoeff a b c d τC τD * gammaCoeff b d τC τD := by
  rw [Real.sq_sqrt hΔ, discriminant_def]

/-- **Equation (14)**: when $\alpha \ne 0$ and $\beta^2 - 4\alpha\gamma \ge 0$,
$x$ solves $\alpha x^2 + \beta x + \gamma = 0$ if and only if $x = \bar{x}_+$ or $x = \bar{x}_-$. -/
theorem stationaryQuadratic_eq_zero_iff_root {a b c d τC τD x : ℝ}
    (hα : alphaCoeff a b c d τC τD ≠ 0)
    (hΔ : 0 ≤ discriminant a b c d τC τD) :
    stationaryQuadratic a b c d τC τD x = 0 ↔
      x = stationaryRootPlus a b c d τC τD ∨ x = stationaryRootMinus a b c d τC τD := by
  rw [stationaryQuadratic_def, stationaryRootPlus_def, stationaryRootMinus_def]
  have hs := sq_sqrt_discriminant hΔ
  have hcomp :
      4 * alphaCoeff a b c d τC τD *
          (alphaCoeff a b c d τC τD * x ^ 2 + betaCoeff a b c d τC τD * x +
            gammaCoeff b d τC τD) =
        (2 * alphaCoeff a b c d τC τD * x + betaCoeff a b c d τC τD -
          Real.sqrt (discriminant a b c d τC τD)) *
        (2 * alphaCoeff a b c d τC τD * x + betaCoeff a b c d τC τD +
          Real.sqrt (discriminant a b c d τC τD)) := by
    calc
      4 * alphaCoeff a b c d τC τD *
          (alphaCoeff a b c d τC τD * x ^ 2 + betaCoeff a b c d τC τD * x +
            gammaCoeff b d τC τD)
        = (2 * alphaCoeff a b c d τC τD * x + betaCoeff a b c d τC τD) ^ 2 -
            (betaCoeff a b c d τC τD ^ 2 -
              4 * alphaCoeff a b c d τC τD * gammaCoeff b d τC τD) := by ring
      _ = (2 * alphaCoeff a b c d τC τD * x + betaCoeff a b c d τC τD) ^ 2 -
            Real.sqrt (discriminant a b c d τC τD) ^ 2 := by rw [hs]
      _ = (2 * alphaCoeff a b c d τC τD * x + betaCoeff a b c d τC τD -
            Real.sqrt (discriminant a b c d τC τD)) *
          (2 * alphaCoeff a b c d τC τD * x + betaCoeff a b c d τC τD +
            Real.sqrt (discriminant a b c d τC τD)) := by ring
  have h4α : 4 * alphaCoeff a b c d τC τD ≠ 0 := mul_ne_zero (by norm_num) hα
  have h2α : 2 * alphaCoeff a b c d τC τD ≠ 0 := mul_ne_zero (by norm_num) hα
  constructor
  · intro hq
    have hmul :
        (2 * alphaCoeff a b c d τC τD * x + betaCoeff a b c d τC τD -
          Real.sqrt (discriminant a b c d τC τD)) *
        (2 * alphaCoeff a b c d τC τD * x + betaCoeff a b c d τC τD +
          Real.sqrt (discriminant a b c d τC τD)) = 0 := by
      rw [← hcomp, hq, mul_zero]
    rcases mul_eq_zero.mp hmul with hp | hm
    · left
      rw [eq_div_iff h2α]
      linarith
    · right
      rw [eq_div_iff h2α]
      linarith
  · rintro (rfl | rfl)
    · have h1 :
          2 * alphaCoeff a b c d τC τD *
            ((-betaCoeff a b c d τC τD + Real.sqrt (discriminant a b c d τC τD)) /
              (2 * alphaCoeff a b c d τC τD)) +
            betaCoeff a b c d τC τD - Real.sqrt (discriminant a b c d τC τD) = 0 := by
        rw [mul_div_cancel₀ _ h2α]
        ring
      have h2 :
          4 * alphaCoeff a b c d τC τD *
            (alphaCoeff a b c d τC τD *
                ((-betaCoeff a b c d τC τD + Real.sqrt (discriminant a b c d τC τD)) /
                  (2 * alphaCoeff a b c d τC τD)) ^ 2 +
              betaCoeff a b c d τC τD *
                ((-betaCoeff a b c d τC τD + Real.sqrt (discriminant a b c d τC τD)) /
                  (2 * alphaCoeff a b c d τC τD)) +
              gammaCoeff b d τC τD) = 0 := by
        rw [hcomp, h1, zero_mul]
      exact (mul_eq_zero.mp h2).resolve_left h4α
    · have h1 :
          2 * alphaCoeff a b c d τC τD *
            ((-betaCoeff a b c d τC τD - Real.sqrt (discriminant a b c d τC τD)) /
              (2 * alphaCoeff a b c d τC τD)) +
            betaCoeff a b c d τC τD + Real.sqrt (discriminant a b c d τC τD) = 0 := by
        rw [mul_div_cancel₀ _ h2α]
        ring
      have h2 :
          4 * alphaCoeff a b c d τC τD *
            (alphaCoeff a b c d τC τD *
                ((-betaCoeff a b c d τC τD - Real.sqrt (discriminant a b c d τC τD)) /
                  (2 * alphaCoeff a b c d τC τD)) ^ 2 +
              betaCoeff a b c d τC τD *
                ((-betaCoeff a b c d τC τD - Real.sqrt (discriminant a b c d τC τD)) /
                  (2 * alphaCoeff a b c d τC τD)) +
              gammaCoeff b d τC τD) = 0 := by
        rw [hcomp, h1, mul_zero]
      exact (mul_eq_zero.mp h2).resolve_left h4α

/-- **Equal-delay collapse (Section 3, line 223)**: when $\tau_C = \tau_D = \tau$, the quadratic
coefficient $\alpha$ vanishes and the stationary quadratic factors as
$(1 + \tau) \bigl((a - b - c + d) x + (b - d)\bigr)$. -/
theorem stationaryQuadratic_equalDelays (a b c d τ x : ℝ) :
    stationaryQuadratic a b c d τ τ x =
      (1 + τ) * ((a - b - c + d) * x + (b - d)) := by
  rw [stationaryQuadratic_def, alphaCoeff_def, betaCoeff_def, gammaCoeff_def]
  ring

/-- When $\tau_C = \tau_D = \tau$ with $1 + \tau \ne 0$ and `HasUniqueInteriorNash a b c d`,
Equation (13) has the unique solution $\bar{x} = \frac{b - d}{b - d + c - a}$. -/
theorem stationaryQuadratic_equalDelays_iff {a b c d τ x : ℝ}
    (h : HasUniqueInteriorNash a b c d) (hτ : 1 + τ ≠ 0) :
    stationaryQuadratic a b c d τ τ x = 0 ↔ x = noDelayInteriorEquilibrium a b c d := by
  rw [stationaryQuadratic_equalDelays, mul_eq_zero, or_iff_right hτ, noDelayInteriorEquilibrium_def]
  have hden : b - d + c - a ≠ 0 := h.denom_ne_zero
  constructor
  · intro hx
    rw [eq_div_iff hden]
    linarith
  · intro hx
    have hmul : x * (b - d + c - a) = b - d := by
      rw [hx, div_mul_cancel₀ _ hden]
    linarith

/-- The quadratic coefficient $\alpha$ depends continuously on $(\tau_C, \tau_D)$. -/
theorem continuous_alphaCoeff (a b c d : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ alphaCoeff a b c d p.1 p.2) := by
  unfold alphaCoeff
  fun_prop

/-- The linear coefficient $\beta$ depends continuously on $(\tau_C, \tau_D)$. -/
theorem continuous_betaCoeff (a b c d : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ betaCoeff a b c d p.1 p.2) := by
  unfold betaCoeff
  fun_prop

/-- The constant coefficient $\gamma$ depends continuously on $(\tau_C, \tau_D)$. -/
theorem continuous_gammaCoeff (b d : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ gammaCoeff b d p.1 p.2) := by
  unfold gammaCoeff
  fun_prop

/-- The quadratic discriminant $\Delta = \beta^2 - 4\alpha\gamma$ depends continuously on
$(\tau_C, \tau_D)$. -/
theorem continuous_discriminant (a b c d : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ discriminant a b c d p.1 p.2) := by
  unfold discriminant alphaCoeff betaCoeff gammaCoeff
  fun_prop

/-- Continuity of the stationary quadratic polynomial in $x$. -/
theorem continuous_stationaryQuadratic_x (a b c d τC τD : ℝ) :
    Continuous (stationaryQuadratic a b c d τC τD) := by
  unfold stationaryQuadratic alphaCoeff betaCoeff gammaCoeff
  fun_prop

/-- **Continuous dependence on $(\tau_C, \tau_D)$ off $\alpha = 0$**: whenever
$\alpha(\tau_C, \tau_D) \ne 0$, `stationaryRootPlus` is continuous in $(\tau_C, \tau_D)$. -/
theorem continuousAt_stationaryRootPlus {a b c d : ℝ} {p : ℝ × ℝ}
    (hα : alphaCoeff a b c d p.1 p.2 ≠ 0) :
    ContinuousAt (fun q : ℝ × ℝ ↦ stationaryRootPlus a b c d q.1 q.2) p := by
  unfold stationaryRootPlus discriminant alphaCoeff betaCoeff gammaCoeff
  refine ContinuousAt.div ?_ ?_ (mul_ne_zero (by norm_num) hα)
  · fun_prop
  · fun_prop

/-- **Continuous dependence on $(\tau_C, \tau_D)$ off $\alpha = 0$**: whenever
$\alpha(\tau_C, \tau_D) \ne 0$, `stationaryRootMinus` is continuous in $(\tau_C, \tau_D)$. -/
theorem continuousAt_stationaryRootMinus {a b c d : ℝ} {p : ℝ × ℝ}
    (hα : alphaCoeff a b c d p.1 p.2 ≠ 0) :
    ContinuousAt (fun q : ℝ × ℝ ↦ stationaryRootMinus a b c d q.1 q.2) p := by
  unfold stationaryRootMinus discriminant alphaCoeff betaCoeff gammaCoeff
  refine ContinuousAt.div ?_ ?_ (mul_ne_zero (by norm_num) hα)
  · fun_prop
  · fun_prop

/-- **Rationalized continuous branch across the diagonal $\tau_C = \tau_D$**: when
$\alpha \ne 0$, $\Delta \ge 0$, and $-\beta - \sqrt{\Delta} \ne 0$, `stationaryRootPlus` equals
$\frac{2 \gamma}{-\beta - \sqrt{\beta^2 - 4\alpha\gamma}}$. -/
theorem stationaryRootPlus_eq_rationalized {a b c d τC τD : ℝ}
    (hα : alphaCoeff a b c d τC τD ≠ 0)
    (hΔ : 0 ≤ discriminant a b c d τC τD)
    (hden : -betaCoeff a b c d τC τD - Real.sqrt (discriminant a b c d τC τD) ≠ 0) :
    stationaryRootPlus a b c d τC τD =
      (2 * gammaCoeff b d τC τD) /
        (-betaCoeff a b c d τC τD - Real.sqrt (discriminant a b c d τC τD)) := by
  rw [stationaryRootPlus_def]
  have hs := sq_sqrt_discriminant hΔ
  rw [div_eq_div_iff (mul_ne_zero (by norm_num) hα) hden]
  calc
    (-betaCoeff a b c d τC τD + Real.sqrt (discriminant a b c d τC τD)) *
        (-betaCoeff a b c d τC τD - Real.sqrt (discriminant a b c d τC τD))
      = betaCoeff a b c d τC τD ^ 2 - Real.sqrt (discriminant a b c d τC τD) ^ 2 := by ring
    _ = 4 * alphaCoeff a b c d τC τD * gammaCoeff b d τC τD := by rw [hs]; ring
    _ = 2 * gammaCoeff b d τC τD * (2 * alphaCoeff a b c d τC τD) := by ring

/-- Dual rationalized root identity for `stationaryRootMinus`, removing the apparent singularity at
$\alpha = 0$ when $-\beta + \sqrt{\Delta} \ne 0$ (as happens in the Snowdrift game where
$\beta < 0$). -/
theorem stationaryRootMinus_eq_rationalized {a b c d τC τD : ℝ}
    (hα : alphaCoeff a b c d τC τD ≠ 0)
    (hΔ : 0 ≤ discriminant a b c d τC τD)
    (hden : -betaCoeff a b c d τC τD + Real.sqrt (discriminant a b c d τC τD) ≠ 0) :
    stationaryRootMinus a b c d τC τD =
      (2 * gammaCoeff b d τC τD) /
        (-betaCoeff a b c d τC τD + Real.sqrt (discriminant a b c d τC τD)) := by
  rw [stationaryRootMinus_def]
  have hs := sq_sqrt_discriminant hΔ
  rw [div_eq_div_iff (mul_ne_zero (by norm_num) hα) hden]
  calc
    (-betaCoeff a b c d τC τD - Real.sqrt (discriminant a b c d τC τD)) *
        (-betaCoeff a b c d τC τD + Real.sqrt (discriminant a b c d τC τD))
      = betaCoeff a b c d τC τD ^ 2 - Real.sqrt (discriminant a b c d τC τD) ^ 2 := by ring
    _ = 4 * alphaCoeff a b c d τC τD * gammaCoeff b d τC τD := by rw [hs]; ring
    _ = 2 * gammaCoeff b d τC τD * (2 * alphaCoeff a b c d τC τD) := by ring

/-- Rationalized interior stationary branch for the two regimes of `HasUniqueInteriorNash`:
- when $a < c$ and $d < b$ (anti-coordination, $\beta(\tau, \tau) < 0$), uses
  $2\gamma / (-\beta + \sqrt{\Delta})$ (`stationaryRootMinus_eq_rationalized`);
- when $c < a$ and $b < d$ (coordination, $\beta(\tau, \tau) > 0$), uses
  $2\gamma / (-\beta - \sqrt{\Delta})$ (`stationaryRootPlus_eq_rationalized`).
This removes the removable singularity along $\alpha = 0$ (including $(0, 0)$, the equal-delay
diagonal $\tau_C = \tau_D$, and linear games like Stag-hunt where $\alpha \equiv 0$). -/
noncomputable def rationalizedStationaryRoot (a b c d τC τD : ℝ) : ℝ :=
  if a < c ∧ d < b then
    2 * gammaCoeff b d τC τD /
      (-betaCoeff a b c d τC τD + Real.sqrt (discriminant a b c d τC τD))
  else
    2 * gammaCoeff b d τC τD /
      (-betaCoeff a b c d τC τD - Real.sqrt (discriminant a b c d τC τD))

/-- Definitional unfolding of `rationalizedStationaryRoot`. -/
theorem rationalizedStationaryRoot_def (a b c d τC τD : ℝ) :
    rationalizedStationaryRoot a b c d τC τD =
      if a < c ∧ d < b then
        2 * gammaCoeff b d τC τD /
          (-betaCoeff a b c d τC τD + Real.sqrt (discriminant a b c d τC τD))
      else
        2 * gammaCoeff b d τC τD /
          (-betaCoeff a b c d τC τD - Real.sqrt (discriminant a b c d τC τD)) := rfl

/-- On the anti-coordination branch ($a < c, d < b$), `rationalizedStationaryRoot` agrees with
$2\gamma / (-\beta + \sqrt{\Delta})$. -/
theorem rationalizedStationaryRoot_of_antiCoord {a b c d : ℝ} (hac : a < c) (hdb : d < b)
    (τC τD : ℝ) :
    rationalizedStationaryRoot a b c d τC τD =
      2 * gammaCoeff b d τC τD /
        (-betaCoeff a b c d τC τD + Real.sqrt (discriminant a b c d τC τD)) := by
  simp [rationalizedStationaryRoot_def, hac, hdb]

/-- Off the anti-coordination branch (e.g. in the coordination regime $c < a, b < d$),
`rationalizedStationaryRoot` agrees with $2\gamma / (-\beta - \sqrt{\Delta})$. -/
theorem rationalizedStationaryRoot_of_not_antiCoord {a b c d : ℝ}
    (hnot : ¬ (a < c ∧ d < b)) (τC τD : ℝ) :
    rationalizedStationaryRoot a b c d τC τD =
      2 * gammaCoeff b d τC τD /
        (-betaCoeff a b c d τC τD - Real.sqrt (discriminant a b c d τC τD)) := by
  simp [rationalizedStationaryRoot_def, hnot]

/-- On the equal-delay diagonal $\tau_C = \tau_D = \tau$ with $1 + \tau > 0$ (including
$(0, 0)$) and under `HasUniqueInteriorNash a b c d`, `rationalizedStationaryRoot` equals the
delay-free equilibrium $\bar{x} = (b - d) / (b - d + c - a)$ and its denominator is nonzero. -/
theorem rationalizedStationaryRoot_equalDelays {a b c d τ : ℝ}
    (h : HasUniqueInteriorNash a b c d) (hτ : 0 < 1 + τ) :
    rationalizedStationaryRoot a b c d τ τ = noDelayInteriorEquilibrium a b c d := by
  have hα : alphaCoeff a b c d τ τ = 0 := by rw [alphaCoeff_def]; ring
  have hβ : betaCoeff a b c d τ τ = (1 + τ) * (a - b - c + d) := by
    rw [betaCoeff_def]; ring
  have hγ : gammaCoeff b d τ τ = (1 + τ) * (b - d) := by rw [gammaCoeff_def]; ring
  have hΔ : discriminant a b c d τ τ = ((1 + τ) * (a - b - c + d)) ^ 2 := by
    rw [discriminant_def, hα, hβ]
    ring
  have hden : b - d + c - a ≠ 0 := h.denom_ne_zero
  have h1τ : 1 + τ ≠ 0 := ne_of_gt hτ
  rcases h with ⟨hac, hdb⟩ | ⟨hca, hbd⟩
  · rw [rationalizedStationaryRoot_of_antiCoord hac hdb, hβ, hγ, hΔ]
    have hnonpos : (1 + τ) * (a - b - c + d) < 0 := mul_neg_of_pos_of_neg hτ (by linarith)
    rw [Real.sqrt_sq_eq_abs, abs_of_neg hnonpos, noDelayInteriorEquilibrium_def]
    have hsum : -((1 + τ) * (a - b - c + d)) + -((1 + τ) * (a - b - c + d)) =
        2 * (1 + τ) * (b - d + c - a) := by ring
    rw [hsum]
    field_simp [hden, h1τ]
  · have hnot : ¬ (a < c ∧ d < b) := fun ⟨hac, _⟩ ↦ by linarith
    rw [rationalizedStationaryRoot_of_not_antiCoord hnot, hβ, hγ, hΔ]
    have hpos : 0 < (1 + τ) * (a - b - c + d) := mul_pos hτ (by linarith)
    rw [Real.sqrt_sq (le_of_lt hpos), noDelayInteriorEquilibrium_def]
    have hsum : -((1 + τ) * (a - b - c + d)) - (1 + τ) * (a - b - c + d) =
        2 * (1 + τ) * (b - d + c - a) := by ring
    rw [hsum]
    field_simp [hden, h1τ]

/-- On the open neighborhood where $\alpha x^2 + \beta x + \gamma$ has real roots ($\Delta \ge 0$)
and the rationalized denominator is nonzero, `rationalizedStationaryRoot` solves
`stationaryQuadratic a b c d τC τD x = 0`. -/
theorem stationaryQuadratic_rationalizedStationaryRoot {a b c d τC τD : ℝ}
    (hΔ : 0 ≤ discriminant a b c d τC τD)
    (hden : if a < c ∧ d < b then
        -betaCoeff a b c d τC τD + Real.sqrt (discriminant a b c d τC τD) ≠ 0
      else
        -betaCoeff a b c d τC τD - Real.sqrt (discriminant a b c d τC τD) ≠ 0) :
    stationaryQuadratic a b c d τC τD (rationalizedStationaryRoot a b c d τC τD) = 0 := by
  have hs := sq_sqrt_discriminant hΔ
  by_cases hanti : a < c ∧ d < b
  · simp only [hanti, and_self, ↓reduceIte] at hden
    rw [rationalizedStationaryRoot_of_antiCoord hanti.1 hanti.2, stationaryQuadratic_def]
    field_simp [hden]
    linear_combination gammaCoeff b d τC τD * hs
  · simp only [hanti, ↓reduceIte] at hden
    rw [rationalizedStationaryRoot_def]
    simp only [hanti, ↓reduceIte, stationaryQuadratic_def]
    field_simp [hden]
    linear_combination gammaCoeff b d τC τD * hs

/-- **General continuous dependence on $(\tau_C, \tau_D)$ (Section 3, line 221; Section 5,
line 319)**: under `HasUniqueInteriorNash a b c d`, `rationalizedStationaryRoot` is continuous at
every equal-delay point $(\tau, \tau)$ with $1 + \tau > 0$ — in particular at $(\tau_C, \tau_D) =
(0, 0)$ — and everywhere on the real-root locus $\{\Delta \ge 0\}$ where its denominator is
nonzero (including all small delays around $(0, 0)$ and all Stag-hunt games where
$\alpha \equiv 0$). -/
theorem continuousAt_rationalizedStationaryRoot_equalDelays {a b c d τ : ℝ}
    (h : HasUniqueInteriorNash a b c d) (hτ : 0 < 1 + τ) :
    ContinuousAt (fun q : ℝ × ℝ ↦ rationalizedStationaryRoot a b c d q.1 q.2) (τ, τ) := by
  have hα : alphaCoeff a b c d τ τ = 0 := by rw [alphaCoeff_def]; ring
  have hβ : betaCoeff a b c d τ τ = (1 + τ) * (a - b - c + d) := by
    rw [betaCoeff_def]; ring
  have hΔ : discriminant a b c d τ τ = ((1 + τ) * (a - b - c + d)) ^ 2 := by
    rw [discriminant_def, hα, hβ]
    ring
  rcases h with ⟨hac, hdb⟩ | ⟨hca, hbd⟩
  · have hfn : (fun q : ℝ × ℝ ↦ rationalizedStationaryRoot a b c d q.1 q.2) =
        fun q : ℝ × ℝ ↦ 2 * gammaCoeff b d q.1 q.2 /
          (-betaCoeff a b c d q.1 q.2 + Real.sqrt (discriminant a b c d q.1 q.2)) := by
      ext q
      exact rationalizedStationaryRoot_of_antiCoord hac hdb q.1 q.2
    rw [hfn]
    have hnonpos : (1 + τ) * (a - b - c + d) < 0 := mul_neg_of_pos_of_neg hτ (by linarith)
    have hden_ne : -betaCoeff a b c d τ τ + Real.sqrt (discriminant a b c d τ τ) ≠ 0 := by
      rw [hβ, hΔ, Real.sqrt_sq_eq_abs, abs_of_neg hnonpos]
      linarith
    unfold discriminant alphaCoeff betaCoeff gammaCoeff at hden_ne ⊢
    refine ContinuousAt.div ?_ ?_ hden_ne
    · fun_prop
    · fun_prop
  · have hnot : ¬ (a < c ∧ d < b) := fun ⟨hac, _⟩ ↦ by linarith
    have hfn : (fun q : ℝ × ℝ ↦ rationalizedStationaryRoot a b c d q.1 q.2) =
        fun q : ℝ × ℝ ↦ 2 * gammaCoeff b d q.1 q.2 /
          (-betaCoeff a b c d q.1 q.2 - Real.sqrt (discriminant a b c d q.1 q.2)) := by
      ext q
      exact rationalizedStationaryRoot_of_not_antiCoord hnot q.1 q.2
    rw [hfn]
    have hpos : 0 < (1 + τ) * (a - b - c + d) := mul_pos hτ (by linarith)
    have hden_ne : -betaCoeff a b c d τ τ - Real.sqrt (discriminant a b c d τ τ) ≠ 0 := by
      rw [hβ, hΔ, Real.sqrt_sq (le_of_lt hpos)]
      linarith
    unfold discriminant alphaCoeff betaCoeff gammaCoeff at hden_ne ⊢
    refine ContinuousAt.div ?_ ?_ hden_ne
    · fun_prop
    · fun_prop

/-- Continuity of `rationalizedStationaryRoot` at any delay pair $(\tau_C, \tau_D)$ where its
denominator is nonzero. -/
theorem continuousAt_rationalizedStationaryRoot {a b c d : ℝ} {p : ℝ × ℝ}
    (hden : if a < c ∧ d < b then
        -betaCoeff a b c d p.1 p.2 + Real.sqrt (discriminant a b c d p.1 p.2) ≠ 0
      else
        -betaCoeff a b c d p.1 p.2 - Real.sqrt (discriminant a b c d p.1 p.2) ≠ 0) :
    ContinuousAt (fun q : ℝ × ℝ ↦ rationalizedStationaryRoot a b c d q.1 q.2) p := by
  by_cases hanti : a < c ∧ d < b
  · simp only [hanti, and_self, ↓reduceIte] at hden
    have hfn : (fun q : ℝ × ℝ ↦ rationalizedStationaryRoot a b c d q.1 q.2) =
        fun q : ℝ × ℝ ↦ 2 * gammaCoeff b d q.1 q.2 /
          (-betaCoeff a b c d q.1 q.2 + Real.sqrt (discriminant a b c d q.1 q.2)) := by
      ext q; exact rationalizedStationaryRoot_of_antiCoord hanti.1 hanti.2 q.1 q.2
    rw [hfn]
    unfold discriminant alphaCoeff betaCoeff gammaCoeff at hden ⊢
    refine ContinuousAt.div ?_ ?_ hden
    · fun_prop
    · fun_prop
  · simp only [hanti, ↓reduceIte] at hden
    have hfn : (fun q : ℝ × ℝ ↦ rationalizedStationaryRoot a b c d q.1 q.2) =
        fun q : ℝ × ℝ ↦ 2 * gammaCoeff b d q.1 q.2 /
          (-betaCoeff a b c d q.1 q.2 - Real.sqrt (discriminant a b c d q.1 q.2)) := by
      ext q; simp [rationalizedStationaryRoot_def, hanti]
    rw [hfn]
    unfold discriminant alphaCoeff betaCoeff gammaCoeff at hden ⊢
    refine ContinuousAt.div ?_ ?_ hden
    · fun_prop
    · fun_prop

end Papers.arxiv_2303_08200
