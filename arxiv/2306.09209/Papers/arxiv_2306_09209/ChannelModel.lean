module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Basharat Rashid, Majed Haddad, Shahid
   Mehraj Shah, "Bayesian Game Formulation of Power Allocation in Multiple Access Wiretap
   Channel with Incomplete CSI", arXiv:2306.09209 (v2), https://arxiv.org/abs/2306.09209.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fading Multiple Access Wiretap Channel Model and Single-State Secrecy Calculus

This module formalizes the physical-layer channel model and single-realization secrecy capacity
calculus from Section II and Section III-A of Rashid, Haddad, and Shah (`arXiv:2306.09209v2`):

1. **Uplink Gaussian wiretap signal model**: received signals $Y$ at the legitimate receiver (Bob)
   and $Z$ at the eavesdropper (Eve) across $K$ transmitting users (`bobReceivedSignal`,
   `eveReceivedSignal`, `channelPowerGain`).
2. **Aggregate interference and effective SINR gains**: multi-user and two-user aggregate
   interference-plus-noise powers $\sigma^2 + \sum_{l \neq k} H_l P_l$ and
   $\psi_{nm}^{b,k} = \sigma^2 + h_n P_{nm}^l$, $\psi_{nm}^{e,k} = \sigma^2 + g_m P_{nm}^l$
   (`multiUserInterference`, `twoUserInterference`), together with the effective channel-to-noise
   ratios $\zeta_{lj}^b = H_k / (\sigma^2 + H_l P_{lj})$ and
   $\zeta_{lj}^e = G_k / (\sigma^2 + G_l P_{lj})$ (`effectiveGain`) and their rational algebraic
   identities (`effectiveGain_div_one_add`, `effectiveGain_cross_mul_eq`).
3. **Instantaneous Shannon capacities and secrecy capacity**: base-2 and natural-logarithm
   instantaneous capacities $C_k^b$ and $C_k^e$ under single-user decoding (`shannonCapacityNat`,
   `shannonCapacityLog2`, `multiUserInstantCapacity`, `multiUserInstantCapacityLog2`), positive-part
   operator $(x)^+ = \max(0, x)$ (`posPart`), instantaneous secrecy utility
   $U_k = (C_k^b - C_k^e)^+$ (`multiUserInstantSecrecy`, `multiUserInstantSecrecyLog2`,
   `singleStateSecrecy`), and degraded-channel secrecy rate
   $\log(1 + \zeta^b p) - \log(1 + \zeta^e p)$ (`degradedStateSecrecy`).
4. **First- and second-order calculus, monotonicity, and concavity**: first derivative
   $\frac{\zeta^b}{1 + \zeta^b p} - \frac{\zeta^e}{1 + \zeta^e p} > 0$ (`degradedStateSecrecyDeriv`,
   `hasDerivAt_degradedStateSecrecy`, `degradedStateSecrecyDeriv_pos`), second derivative
   $(\frac{\zeta^e}{1 + \zeta^e p})^2 - (\frac{\zeta^b}{1 + \zeta^b p})^2 < 0$
   (`degradedStateSecrecySecondDeriv`, `hasDerivAt_degradedStateSecrecyDeriv`,
   `degradedStateSecrecySecondDeriv_eq`, `degradedStateSecrecySecondDeriv_neg`), strict monotonicity
   and strict concavity on $[0, \infty)$ under the degraded channel condition
   $\zeta^b > \zeta^e \ge 0$ (`strictMonoOn_degradedStateSecrecy`,
   `strictConcaveOn_degradedStateSecrecy`, `strictConcaveOn_singleStateSecrecy`), and unconditional
   concavity of `singleStateSecrecy` on $[0, \infty)$ for arbitrary $\zeta^b, \zeta^e \ge 0$
   (`concaveOn_singleStateSecrecy`).

## Main declarations

- `bobReceivedSignal`, `eveReceivedSignal`, `channelPowerGain`: uplink wiretap signal model.
- `multiUserInterference`, `twoUserInterference`, `effectiveGain`, `effectiveGain_div_one_add`,
  `effectiveGain_cross_mul_eq`: interference denominators and effective SINR gain identities.
- `posPart`, `shannonCapacityNat`, `shannonCapacityLog2`, `multiUserInstantCapacity`,
  `multiUserInstantCapacityLog2`, `multiUserInstantSecrecy`, `multiUserInstantSecrecyLog2`,
  `singleStateSecrecy`, `degradedStateSecrecy`: instantaneous capacities and secrecy utilities.
- `degradedStateSecrecyDeriv`, `degradedStateSecrecySecondDeriv`, `hasDerivAt_degradedStateSecrecy`,
  `hasDerivAt_degradedStateSecrecyDeriv`, `degradedStateSecrecyDeriv_pos`,
  `degradedStateSecrecySecondDeriv_eq`, `degradedStateSecrecySecondDeriv_neg`,
  `strictMonoOn_degradedStateSecrecy`, `strictConcaveOn_degradedStateSecrecy`,
  `concaveOn_singleStateSecrecy`: single-state derivatives, monotonicity, and concavity theorems.

## Source correspondence

Anchored to `main.tex` (`arXiv:2306.09209v2`):

- `\label{eq:1}` (lines 57–61): `bobReceivedSignal`, `eveReceivedSignal`, `channelPowerGain`.
- `\label{eq:2}` (lines 65–68) and `\label{eq:9}` (lines 106–109): `posPart`,
  `multiUserInstantSecrecy`, `multiUserInstantSecrecyLog2`.
- `\label{eq:3}`, `\label{eq:4}` (lines 71–76) and `\label{eq:6}`, `\label{eq:7}` (lines 85–90):
  `multiUserInterference`, `shannonCapacityNat`, `shannonCapacityLog2`,
  `multiUserInstantCapacity`, `multiUserInstantCapacityLog2`,
  `multiUserInstantSecrecyLog2_eq_div_log_two`.
- `\label{eq:15}` (lines 170–174): `singleStateSecrecy`, `degradedStateSecrecy`,
  `singleStateSecrecy_eq_degradedStateSecrecy`, `concaveOn_singleStateSecrecy`,
  `strictConcaveOn_singleStateSecrecy`.
- `\label{eq:16}` (lines 177–180) and Section IV lines 275, 291–292: `twoUserInterference`,
  `effectiveGain`, `effectiveGain_pos`, `effectiveGain_div_one_add`, `effectiveGain_cross_mul_eq`.
- `\label{eq:17}` (lines 182–185): `degradedStateSecrecyDeriv`, `hasDerivAt_degradedStateSecrecy`,
  `degradedStateSecrecyDeriv_eq`, `degradedStateSecrecyDeriv_pos`,
  `strictMonoOn_degradedStateSecrecy`.
- `\label{eq:18}` (lines 201–204) and lines 227–232: `degradedStateSecrecySecondDeriv`,
  `hasDerivAt_degradedStateSecrecyDeriv`, `degradedStateSecrecySecondDeriv_eq`,
  `degradedStateSecrecySecondDeriv_neg`, `concaveOn_degradedStateSecrecy`,
  `strictConcaveOn_degradedStateSecrecy`.

## Formalization notes

- In the common-denominator expansion (Eq. (21)) of `\label{eq:18}` on lines 228–232 of
  `main.tex`, the numerator cross term omits a factor of `2` and the
  second denominator factor is printed as `(1 + \zeta_{ki}^b P_{lj})^2` instead of
  `(1 + \zeta_{lj}^b P_{ki})^2` (`not_eq_literalSecondDerivExpansion`);
  `degradedStateSecrecySecondDeriv_eq` proves the exact rational identity and
  `degradedStateSecrecySecondDeriv_neg` confirms that strict negativity `< 0` holds unchanged
  whenever `0 ≤ \zeta^e < \zeta^b` and `0 ≤ p`.
-/

@[expose] public section

namespace Papers.arxiv_2306_09209

open Set

/-! ### Section II: Uplink Gaussian wiretap signal model -/

section SignalModel

variable {K : Type*} [Fintype K]

/-- Received signal $Y = \sum_{k=1}^K \widetilde{H}_k X_k + N^b$ at the legitimate receiver (Bob)
in a $K$-user uplink multiple-access wiretap channel. -/
def bobReceivedSignal (hTilde X : K → ℝ) (noiseB : ℝ) : ℝ :=
  ∑ k, hTilde k * X k + noiseB

/-- Definitional equality for `bobReceivedSignal`. -/
theorem bobReceivedSignal_def (hTilde X : K → ℝ) (noiseB : ℝ) :
    bobReceivedSignal hTilde X noiseB = ∑ k, hTilde k * X k + noiseB := rfl

@[simp, grind =]
theorem bobReceivedSignal_zero_noise (hTilde X : K → ℝ) :
    bobReceivedSignal hTilde X 0 = ∑ k, hTilde k * X k := add_zero _

/-- Received signal $Z = \sum_{k=1}^K \widetilde{G}_k X_k + N^e$ at the eavesdropper (Eve) in a
$K$-user uplink multiple-access wiretap channel. -/
def eveReceivedSignal (gTilde X : K → ℝ) (noiseE : ℝ) : ℝ :=
  ∑ k, gTilde k * X k + noiseE

/-- Definitional equality for `eveReceivedSignal`. -/
theorem eveReceivedSignal_def (gTilde X : K → ℝ) (noiseE : ℝ) :
    eveReceivedSignal gTilde X noiseE = ∑ k, gTilde k * X k + noiseE := rfl

@[simp, grind =]
theorem eveReceivedSignal_zero_noise (gTilde X : K → ℝ) :
    eveReceivedSignal gTilde X 0 = ∑ k, gTilde k * X k := add_zero _

/-- Squared channel power gain $H_k = \widetilde{H}_k^2$ associated with amplitude gain
$\widetilde{H}_k$. -/
def channelPowerGain (amp : ℝ) : ℝ := amp ^ 2

/-- Definitional equality for `channelPowerGain`. -/
theorem channelPowerGain_def (amp : ℝ) : channelPowerGain amp = amp ^ 2 := rfl

/-- Channel power gains $H_k = \widetilde{H}_k^2$ are always nonnegative. -/
theorem channelPowerGain_nonneg (amp : ℝ) : 0 ≤ channelPowerGain amp := sq_nonneg amp

/-- Channel power gain is strictly positive whenever the amplitude gain is nonzero. -/
theorem channelPowerGain_pos {amp : ℝ} (h : amp ≠ 0) : 0 < channelPowerGain amp :=
  sq_pos_of_ne_zero h

end SignalModel

/-! ### Aggregate interference and effective SINR gains -/

section InterferenceAndEffectiveGain

variable {K : Type*} [Fintype K] [DecidableEq K]

/-- Multi-user aggregate interference-plus-noise power
$\sigma^2 + \sum_{l \neq k} H_l P_l$ experienced by user $k$ under single-user decoding. -/
def multiUserInterference (sigmaSq : ℝ) (gain power : K → ℝ) (k : K) : ℝ :=
  sigmaSq + ∑ l ∈ Finset.univ.erase k, gain l * power l

/-- Definitional equality for `multiUserInterference`. -/
theorem multiUserInterference_def (sigmaSq : ℝ) (gain power : K → ℝ) (k : K) :
    multiUserInterference sigmaSq gain power k =
      sigmaSq + ∑ l ∈ Finset.univ.erase k, gain l * power l := rfl

/-- Multi-user aggregate interference-plus-noise power is at least the background noise variance
$\sigma^2$ when all channel gains and transmit powers are nonnegative. -/
theorem le_multiUserInterference {sigmaSq : ℝ} {gain power : K → ℝ}
    (hgain : ∀ l, 0 ≤ gain l) (hpow : ∀ l, 0 ≤ power l) (k : K) :
    sigmaSq ≤ multiUserInterference sigmaSq gain power k := by
  rw [multiUserInterference_def, le_add_iff_nonneg_right]
  exact Finset.sum_nonneg fun l _ ↦ mul_nonneg (hgain l) (hpow l)

/-- Multi-user aggregate interference-plus-noise power is strictly positive when $\sigma^2 > 0$ and
all channel gains and transmit powers are nonnegative. -/
theorem multiUserInterference_pos {sigmaSq : ℝ} {gain power : K → ℝ}
    (hsigma : 0 < sigmaSq) (hgain : ∀ l, 0 ≤ gain l) (hpow : ∀ l, 0 ≤ power l) (k : K) :
    0 < multiUserInterference sigmaSq gain power k :=
  hsigma.trans_le (le_multiUserInterference hgain hpow k)

/-- User $k$'s aggregate interference-plus-noise denominator is invariant under unilateral changes
to user $k$'s own transmit power. -/
@[simp, grind =]
theorem multiUserInterference_update_self (sigmaSq : ℝ) (gain power : K → ℝ) (k : K) (p : ℝ) :
    multiUserInterference sigmaSq gain (Function.update power k p) k =
      multiUserInterference sigmaSq gain power k := by
  rw [multiUserInterference_def, multiUserInterference_def]
  congr 1
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]

/-- Adding user $k$'s received signal power $H_k P_k$ to `multiUserInterference` recovers total
received power-plus-noise $\sigma^2 + \sum_{l=1}^K H_l P_l$. -/
theorem multiUserInterference_add_self (sigmaSq : ℝ) (gain power : K → ℝ) (k : K) :
    multiUserInterference sigmaSq gain power k + gain k * power k =
      sigmaSq + ∑ l, gain l * power l := by
  rw [multiUserInterference_def, add_assoc, Finset.sum_erase_add _ _ (Finset.mem_univ k)]

/-- Two-user aggregate interference-plus-noise power $\psi = \sigma^2 + H_l P_{lj}$ observed by
user $k$ when opponent $l$ transmits with power $P_{lj}$ across channel gain $H_l$. -/
def twoUserInterference (sigmaSq oppGain oppPower : ℝ) : ℝ :=
  sigmaSq + oppGain * oppPower

/-- Definitional equality for `twoUserInterference`. -/
theorem twoUserInterference_def (sigmaSq oppGain oppPower : ℝ) :
    twoUserInterference sigmaSq oppGain oppPower = sigmaSq + oppGain * oppPower := rfl

@[simp]
theorem twoUserInterference_zero_power (sigmaSq oppGain : ℝ) :
    twoUserInterference sigmaSq oppGain 0 = sigmaSq := by simp [twoUserInterference_def]

/-- Two-user aggregate interference-plus-noise is at least $\sigma^2$ for nonnegative opponent gain
and power. -/
theorem le_twoUserInterference {sigmaSq oppGain oppPower : ℝ}
    (hgain : 0 ≤ oppGain) (hpow : 0 ≤ oppPower) :
    sigmaSq ≤ twoUserInterference sigmaSq oppGain oppPower := by
  rw [twoUserInterference_def, le_add_iff_nonneg_right]
  exact mul_nonneg hgain hpow

/-- Two-user aggregate interference-plus-noise is strictly positive when $\sigma^2 > 0$,
$H_l \ge 0$, and $P_{lj} \ge 0$. -/
theorem twoUserInterference_pos {sigmaSq oppGain oppPower : ℝ}
    (hsigma : 0 < sigmaSq) (hgain : 0 ≤ oppGain) (hpow : 0 ≤ oppPower) :
    0 < twoUserInterference sigmaSq oppGain oppPower :=
  hsigma.trans_le (le_twoUserInterference hgain hpow)

/-- Effective SINR gain coefficient $\zeta_{lj} = \frac{H_k}{\sigma^2 + H_l P_{lj}}$ for user $k$
with own channel gain $H_k$ against opponent channel gain $H_l$ and power $P_{lj}$. -/
noncomputable def effectiveGain (ownGain sigmaSq oppGain oppPower : ℝ) : ℝ :=
  ownGain / (sigmaSq + oppGain * oppPower)

/-- Definitional equality for `effectiveGain`. -/
theorem effectiveGain_def (ownGain sigmaSq oppGain oppPower : ℝ) :
    effectiveGain ownGain sigmaSq oppGain oppPower =
      ownGain / (sigmaSq + oppGain * oppPower) := rfl

/-- `effectiveGain` expressed as `ownGain / twoUserInterference sigmaSq oppGain oppPower`. -/
theorem effectiveGain_eq_div_twoUserInterference (ownGain sigmaSq oppGain oppPower : ℝ) :
    effectiveGain ownGain sigmaSq oppGain oppPower =
      ownGain / twoUserInterference sigmaSq oppGain oppPower := rfl

@[simp]
theorem effectiveGain_zero_own (sigmaSq oppGain oppPower : ℝ) :
    effectiveGain 0 sigmaSq oppGain oppPower = 0 := zero_div _

/-- Effective SINR gain $\zeta_{lj}$ is nonnegative when own gain $H_k \ge 0$, $\sigma^2 > 0$,
$H_l \ge 0$, and $P_{lj} \ge 0$. -/
theorem effectiveGain_nonneg {ownGain sigmaSq oppGain oppPower : ℝ}
    (hown : 0 ≤ ownGain) (hsigma : 0 < sigmaSq) (hopp : 0 ≤ oppGain) (hpow : 0 ≤ oppPower) :
    0 ≤ effectiveGain ownGain sigmaSq oppGain oppPower :=
  div_nonneg hown (twoUserInterference_pos hsigma hopp hpow).le

/-- Effective SINR gain $\zeta_{lj}$ is strictly positive when own gain $H_k > 0$, $\sigma^2 > 0$,
$H_l \ge 0$, and $P_{lj} \ge 0$. -/
theorem effectiveGain_pos {ownGain sigmaSq oppGain oppPower : ℝ}
    (hown : 0 < ownGain) (hsigma : 0 < sigmaSq) (hopp : 0 ≤ oppGain) (hpow : 0 ≤ oppPower) :
    0 < effectiveGain ownGain sigmaSq oppGain oppPower :=
  div_pos hown (twoUserInterference_pos hsigma hopp hpow)

/-- Rational simplification $\frac{\zeta_{lj}}{1 + \zeta_{lj} P_{ki}} =
\frac{H_k}{\sigma^2 + H_l P_{lj} + H_k P_{ki}}$ connecting the effective-gain marginal ratio to the
unnormalized total-interference fraction. -/
theorem effectiveGain_div_one_add {ownGain sigmaSq oppGain oppPower ownPower : ℝ}
    (hdenom : sigmaSq + oppGain * oppPower ≠ 0) :
    effectiveGain ownGain sigmaSq oppGain oppPower /
        (1 + effectiveGain ownGain sigmaSq oppGain oppPower * ownPower) =
      ownGain / (sigmaSq + oppGain * oppPower + ownGain * ownPower) := by
  rw [effectiveGain_def]
  have h1 : 1 + ownGain / (sigmaSq + oppGain * oppPower) * ownPower =
      (sigmaSq + oppGain * oppPower + ownGain * ownPower) / (sigmaSq + oppGain * oppPower) := by
    rw [div_mul_eq_mul_div, one_add_div hdenom]
  rw [h1, div_div_div_cancel_right₀ hdenom]

/-- Cross-player product identity showing that the factorized expression
$\frac{\zeta_{lj} \zeta_{ki}}{(1 + \zeta_{lj} P_{ki})(1 + \zeta_{ki} P_{lj})}$ equals
$\frac{H_k H_l}{(\sigma^2 + H_l P_{lj} + H_k P_{ki})^2}$. -/
theorem effectiveGain_cross_mul_eq {gainK gainL sigmaSq powK powL : ℝ}
    (hL : sigmaSq + gainL * powL ≠ 0) (hK : sigmaSq + gainK * powK ≠ 0) :
    (effectiveGain gainK sigmaSq gainL powL * effectiveGain gainL sigmaSq gainK powK) /
        ((1 + effectiveGain gainK sigmaSq gainL powL * powK) *
          (1 + effectiveGain gainL sigmaSq gainK powK * powL)) =
      (gainK * gainL) / (sigmaSq + gainL * powL + gainK * powK) ^ 2 := by
  rw [← div_mul_div_comm, effectiveGain_div_one_add hL, effectiveGain_div_one_add hK]
  have hcomm : sigmaSq + gainK * powK + gainL * powL =
      sigmaSq + gainL * powL + gainK * powK := by ring
  rw [hcomm, div_mul_div_comm, sq]

/-- Derivative of $\frac{H_k}{\sigma^2 + H_l p_L + H_k P_{ki}}$ with respect to the opponent's
power $p_L$ at $P_{lj}$, yielding
$-\frac{\zeta_{lj} \zeta_{ki}}{(1 + \zeta_{lj} P_{ki})(1 + \zeta_{ki} P_{lj})}$. -/
theorem hasDerivAt_effectiveGain_div_one_add_oppPower {gainK gainL sigmaSq powK powL : ℝ}
    (hL : sigmaSq + gainL * powL ≠ 0) (hK : sigmaSq + gainK * powK ≠ 0)
    (htot : sigmaSq + gainL * powL + gainK * powK ≠ 0) :
    HasDerivAt
      (fun pL ↦ gainK / (sigmaSq + gainL * pL + gainK * powK))
      (-((effectiveGain gainK sigmaSq gainL powL * effectiveGain gainL sigmaSq gainK powK) /
        ((1 + effectiveGain gainK sigmaSq gainL powL * powK) *
          (1 + effectiveGain gainL sigmaSq gainK powK * powL))))
      powL := by
  rw [effectiveGain_cross_mul_eq hL hK]
  have hinner : HasDerivAt (fun pL ↦ sigmaSq + gainL * pL + gainK * powK) gainL powL := by
    have hmul : HasDerivAt (fun pL ↦ gainL * pL) (gainL * 1) powL :=
      (hasDerivAt_id' powL).const_mul gainL
    simpa only [mul_one] using (hmul.const_add sigmaSq).add_const (gainK * powK)
  have hdiv := (hasDerivAt_const powL gainK).div hinner htot
  refine hdiv.congr_deriv ?_
  ring

end InterferenceAndEffectiveGain

/-! ### Instantaneous Shannon capacities and secrecy capacity -/

section InstantaneousCapacity

/-- Positive-part truncation $(x)^+ = \max(0, x)$ used in defining secrecy capacity. -/
def posPart (x : ℝ) : ℝ := max 0 x

/-- Definitional equality for `posPart`. -/
theorem posPart_def (x : ℝ) : posPart x = max 0 x := rfl

/-- `posPart x` is always nonnegative. -/
theorem posPart_nonneg (x : ℝ) : 0 ≤ posPart x := le_max_left 0 x

/-- `x ≤ posPart x` for all real $x$. -/
theorem le_posPart (x : ℝ) : x ≤ posPart x := le_max_right 0 x

@[simp, grind =]
theorem posPart_eq_self {x : ℝ} (hx : 0 ≤ x) : posPart x = x := max_eq_right hx

@[simp, grind =]
theorem posPart_eq_zero {x : ℝ} (hx : x ≤ 0) : posPart x = 0 := max_eq_left hx

/-- Positive scaling commutes with `posPart`: $(c x)^+ = c (x)^+$ for $c \ge 0$. -/
theorem posPart_mul_of_nonneg {c : ℝ} (hc : 0 ≤ c) (x : ℝ) :
    posPart (c * x) = c * posPart x := by
  rw [posPart_def, posPart_def, mul_max_of_nonneg _ _ hc, mul_zero]

/-- Instantaneous Shannon capacity $\log(1 + \zeta p)$ in natural-logarithm units (nats/s/Hz). -/
noncomputable def shannonCapacityNat (zeta p : ℝ) : ℝ := Real.log (1 + zeta * p)

/-- Definitional equality for `shannonCapacityNat`. -/
theorem shannonCapacityNat_def (zeta p : ℝ) :
    shannonCapacityNat zeta p = Real.log (1 + zeta * p) := rfl

@[simp]
theorem shannonCapacityNat_zero_right (zeta : ℝ) :
    shannonCapacityNat zeta 0 = 0 := by simp [shannonCapacityNat_def]

@[simp]
theorem shannonCapacityNat_zero_left (p : ℝ) :
    shannonCapacityNat 0 p = 0 := by simp [shannonCapacityNat_def]

/-- Instantaneous Shannon capacity $\log_2(1 + \zeta p)$ in base-2 units (bits/s/Hz). -/
noncomputable def shannonCapacityLog2 (zeta p : ℝ) : ℝ := Real.logb 2 (1 + zeta * p)

/-- Definitional equality for `shannonCapacityLog2`. -/
theorem shannonCapacityLog2_def (zeta p : ℝ) :
    shannonCapacityLog2 zeta p = Real.logb 2 (1 + zeta * p) := rfl

/-- Base-2 Shannon capacity equals natural-logarithm Shannon capacity divided by $\ln 2$. -/
theorem shannonCapacityLog2_eq_div_log_two (zeta p : ℝ) :
    shannonCapacityLog2 zeta p = shannonCapacityNat zeta p / Real.log 2 := rfl

variable {K : Type*} [Fintype K] [DecidableEq K]

/-- Multi-user instantaneous Shannon capacity
$\log\left(1 + \frac{H_k P_k}{\sigma^2 + \sum_{l \neq k} H_l P_l}\right)$ in natural-logarithm
units. -/
noncomputable def multiUserInstantCapacity (sigmaSq : ℝ) (gain power : K → ℝ) (k : K) : ℝ :=
  Real.log (1 + gain k * power k / multiUserInterference sigmaSq gain power k)

/-- Definitional equality for `multiUserInstantCapacity`. -/
theorem multiUserInstantCapacity_def (sigmaSq : ℝ) (gain power : K → ℝ) (k : K) :
    multiUserInstantCapacity sigmaSq gain power k =
      Real.log (1 + gain k * power k / multiUserInterference sigmaSq gain power k) := rfl

/-- Multi-user instantaneous Shannon capacity $\log_2\left(1 + \frac{H_k P_k}{\sigma^2 +
\sum_{l \neq k} H_l P_l}\right)$ in base-2 units (bits/s/Hz). -/
noncomputable def multiUserInstantCapacityLog2 (sigmaSq : ℝ) (gain power : K → ℝ) (k : K) : ℝ :=
  Real.logb 2 (1 + gain k * power k / multiUserInterference sigmaSq gain power k)

/-- Definitional equality for `multiUserInstantCapacityLog2`. -/
theorem multiUserInstantCapacityLog2_def (sigmaSq : ℝ) (gain power : K → ℝ) (k : K) :
    multiUserInstantCapacityLog2 sigmaSq gain power k =
      Real.logb 2 (1 + gain k * power k / multiUserInterference sigmaSq gain power k) := rfl

/-- Base-2 multi-user instantaneous capacity equals natural-log capacity divided by $\ln 2$. -/
theorem multiUserInstantCapacityLog2_eq_div_log_two
    (sigmaSq : ℝ) (gain power : K → ℝ) (k : K) :
    multiUserInstantCapacityLog2 sigmaSq gain power k =
      multiUserInstantCapacity sigmaSq gain power k / Real.log 2 := rfl

/-- Multi-user instantaneous secrecy rate $U_k = (C_k^b - C_k^e)^+$ in natural-logarithm units. -/
noncomputable def multiUserInstantSecrecy
    (sigmaSq : ℝ) (hGain gGain power : K → ℝ) (k : K) : ℝ :=
  posPart (multiUserInstantCapacity sigmaSq hGain power k -
    multiUserInstantCapacity sigmaSq gGain power k)

/-- Definitional equality for `multiUserInstantSecrecy`. -/
theorem multiUserInstantSecrecy_def
    (sigmaSq : ℝ) (hGain gGain power : K → ℝ) (k : K) :
    multiUserInstantSecrecy sigmaSq hGain gGain power k =
      posPart (multiUserInstantCapacity sigmaSq hGain power k -
        multiUserInstantCapacity sigmaSq gGain power k) := rfl

/-- Multi-user instantaneous secrecy rate $U_k = (C_k^b - C_k^e)^+$ in base-2 units. -/
noncomputable def multiUserInstantSecrecyLog2
    (sigmaSq : ℝ) (hGain gGain power : K → ℝ) (k : K) : ℝ :=
  posPart (multiUserInstantCapacityLog2 sigmaSq hGain power k -
    multiUserInstantCapacityLog2 sigmaSq gGain power k)

/-- Definitional equality for `multiUserInstantSecrecyLog2`. -/
theorem multiUserInstantSecrecyLog2_def
    (sigmaSq : ℝ) (hGain gGain power : K → ℝ) (k : K) :
    multiUserInstantSecrecyLog2 sigmaSq hGain gGain power k =
      posPart (multiUserInstantCapacityLog2 sigmaSq hGain power k -
        multiUserInstantCapacityLog2 sigmaSq gGain power k) := rfl

/-- Base-2 instantaneous secrecy rate equals natural-log instantaneous secrecy rate scaled by the
positive constant $(\ln 2)^{-1}$. -/
theorem multiUserInstantSecrecyLog2_eq_div_log_two
    (sigmaSq : ℝ) (hGain gGain power : K → ℝ) (k : K) :
    multiUserInstantSecrecyLog2 sigmaSq hGain gGain power k =
      multiUserInstantSecrecy sigmaSq hGain gGain power k / Real.log 2 := by
  have hlog2 : 0 ≤ (Real.log 2)⁻¹ := inv_nonneg.mpr (Real.log_nonneg one_le_two)
  rw [multiUserInstantSecrecyLog2_def, multiUserInstantSecrecy_def,
    multiUserInstantCapacityLog2_eq_div_log_two, multiUserInstantCapacityLog2_eq_div_log_two,
    ← sub_div, div_eq_inv_mul, div_eq_inv_mul, posPart_mul_of_nonneg hlog2]

/-- Single-state instantaneous secrecy utility
$U(p) = [\log(1 + \zeta^b p) - \log(1 + \zeta^e p)]^+$. -/
noncomputable def singleStateSecrecy (zetaB zetaE p : ℝ) : ℝ :=
  posPart (Real.log (1 + zetaB * p) - Real.log (1 + zetaE * p))

/-- Definitional equality for `singleStateSecrecy`. -/
theorem singleStateSecrecy_def (zetaB zetaE p : ℝ) :
    singleStateSecrecy zetaB zetaE p =
      posPart (Real.log (1 + zetaB * p) - Real.log (1 + zetaE * p)) := rfl

/-- Single-state instantaneous secrecy utility is always nonnegative. -/
theorem singleStateSecrecy_nonneg (zetaB zetaE p : ℝ) :
    0 ≤ singleStateSecrecy zetaB zetaE p := posPart_nonneg _

@[simp]
theorem singleStateSecrecy_zero (zetaB zetaE : ℝ) :
    singleStateSecrecy zetaB zetaE 0 = 0 := by simp [singleStateSecrecy_def]

/-- Untruncated degraded-channel single-state secrecy rate
$\log(1 + \zeta^b p) - \log(1 + \zeta^e p)$ when $\zeta^b \ge \zeta^e \ge 0$. -/
noncomputable def degradedStateSecrecy (zetaB zetaE p : ℝ) : ℝ :=
  Real.log (1 + zetaB * p) - Real.log (1 + zetaE * p)

/-- Definitional equality for `degradedStateSecrecy`. -/
theorem degradedStateSecrecy_def (zetaB zetaE p : ℝ) :
    degradedStateSecrecy zetaB zetaE p =
      Real.log (1 + zetaB * p) - Real.log (1 + zetaE * p) := rfl

@[simp]
theorem degradedStateSecrecy_zero (zetaB zetaE : ℝ) :
    degradedStateSecrecy zetaB zetaE 0 = 0 := by simp [degradedStateSecrecy_def]

@[simp]
theorem degradedStateSecrecy_self (zeta p : ℝ) :
    degradedStateSecrecy zeta zeta p = 0 := sub_self _

/-- Under the degraded channel condition $\zeta^b \ge \zeta^e \ge 0$ and $p \ge 0$, the untruncated
secrecy rate $\log(1 + \zeta^b p) - \log(1 + \zeta^e p)$ is nonnegative. -/
theorem degradedStateSecrecy_nonneg {zetaB zetaE p : ℝ}
    (hE : 0 ≤ zetaE) (hdeg : zetaE ≤ zetaB) (hp : 0 ≤ p) :
    0 ≤ degradedStateSecrecy zetaB zetaE p := by
  rw [degradedStateSecrecy_def, sub_nonneg]
  refine Real.log_le_log (by positivity) ?_
  linarith [mul_le_mul_of_nonneg_right hdeg hp]

/-- Under the strict degraded channel condition $\zeta^b > \zeta^e \ge 0$ and $p > 0$, the
secrecy rate $\log(1 + \zeta^b p) - \log(1 + \zeta^e p)$ is strictly positive. -/
theorem degradedStateSecrecy_pos {zetaB zetaE p : ℝ}
    (hE : 0 ≤ zetaE) (hdeg : zetaE < zetaB) (hp : 0 < p) :
    0 < degradedStateSecrecy zetaB zetaE p := by
  rw [degradedStateSecrecy_def, sub_pos]
  refine Real.log_lt_log (by positivity) ?_
  linarith [mul_lt_mul_of_pos_right hdeg hp]

/-- Under the degraded channel condition $\zeta^b \ge \zeta^e \ge 0$ and $p \ge 0$, the
positive-part truncation in `singleStateSecrecy` is inactive:
`singleStateSecrecy zetaB zetaE p = degradedStateSecrecy zetaB zetaE p`. -/
theorem singleStateSecrecy_eq_degradedStateSecrecy {zetaB zetaE p : ℝ}
    (hE : 0 ≤ zetaE) (hdeg : zetaE ≤ zetaB) (hp : 0 ≤ p) :
    singleStateSecrecy zetaB zetaE p = degradedStateSecrecy zetaB zetaE p :=
  posPart_eq_self (degradedStateSecrecy_nonneg hE hdeg hp)

/-- When the channel is non-degraded ($0 \le \zeta^b \le \zeta^e$) and $p \ge 0$, the single-state
secrecy rate vanishes identically (`singleStateSecrecy zetaB zetaE p = 0`). -/
theorem singleStateSecrecy_eq_zero_of_le {zetaB zetaE p : ℝ}
    (hB : 0 ≤ zetaB) (hndeg : zetaB ≤ zetaE) (hp : 0 ≤ p) :
    singleStateSecrecy zetaB zetaE p = 0 := by
  rw [singleStateSecrecy_def]
  refine posPart_eq_zero (sub_nonpos.mpr ?_)
  refine Real.log_le_log (by positivity) ?_
  linarith [mul_le_mul_of_nonneg_right hndeg hp]

end InstantaneousCapacity

/-! ### First- and second-order calculus and concavity of single-state secrecy -/

section SingleStateCalculus

/-- First derivative $\frac{\zeta^b}{1 + \zeta^b p} - \frac{\zeta^e}{1 + \zeta^e p}$ of the
degraded single-state secrecy rate with respect to transmit power $p$. -/
noncomputable def degradedStateSecrecyDeriv (zetaB zetaE p : ℝ) : ℝ :=
  zetaB / (1 + zetaB * p) - zetaE / (1 + zetaE * p)

/-- Definitional equality for `degradedStateSecrecyDeriv`. -/
theorem degradedStateSecrecyDeriv_def (zetaB zetaE p : ℝ) :
    degradedStateSecrecyDeriv zetaB zetaE p =
      zetaB / (1 + zetaB * p) - zetaE / (1 + zetaE * p) := rfl

/-- Second derivative $\left(\frac{\zeta^e}{1 + \zeta^e p}\right)^2 -
\left(\frac{\zeta^b}{1 + \zeta^b p}\right)^2$ of the degraded single-state secrecy rate with
respect to transmit power $p$. -/
noncomputable def degradedStateSecrecySecondDeriv (zetaB zetaE p : ℝ) : ℝ :=
  (zetaE / (1 + zetaE * p)) ^ 2 - (zetaB / (1 + zetaB * p)) ^ 2

/-- Definitional equality for `degradedStateSecrecySecondDeriv`. -/
theorem degradedStateSecrecySecondDeriv_def (zetaB zetaE p : ℝ) :
    degradedStateSecrecySecondDeriv zetaB zetaE p =
      (zetaE / (1 + zetaE * p)) ^ 2 - (zetaB / (1 + zetaB * p)) ^ 2 := rfl

/-- Common-denominator factorization of `degradedStateSecrecyDeriv`:
$\frac{\zeta^b}{1 + \zeta^b p} - \frac{\zeta^e}{1 + \zeta^e p} =
\frac{\zeta^b - \zeta^e}{(1 + \zeta^b p)(1 + \zeta^e p)}$. -/
theorem degradedStateSecrecyDeriv_eq {zetaB zetaE p : ℝ}
    (hB : 1 + zetaB * p ≠ 0) (hE : 1 + zetaE * p ≠ 0) :
    degradedStateSecrecyDeriv zetaB zetaE p =
      (zetaB - zetaE) / ((1 + zetaB * p) * (1 + zetaE * p)) := by
  rw [degradedStateSecrecyDeriv_def, div_sub_div _ _ hB hE]; congr 1; ring

/-- Under the strict degraded channel condition $0 \le \zeta^e < \zeta^b$ and $p \ge 0$, the first
derivative `degradedStateSecrecyDeriv zetaB zetaE p` is strictly positive. -/
theorem degradedStateSecrecyDeriv_pos {zetaB zetaE p : ℝ}
    (hE : 0 ≤ zetaE) (hdeg : zetaE < zetaB) (hp : 0 ≤ p) :
    0 < degradedStateSecrecyDeriv zetaB zetaE p := by
  have hB : 0 ≤ zetaB := hE.trans hdeg.le
  have h1B : 0 < 1 + zetaB * p := by positivity
  have h1E : 0 < 1 + zetaE * p := by positivity
  rw [degradedStateSecrecyDeriv_eq h1B.ne' h1E.ne']
  exact div_pos (sub_pos.mpr hdeg) (mul_pos h1B h1E)

/-- Under the weak degraded channel condition $0 \le \zeta^e \le \zeta^b$ and $p \ge 0$, the first
derivative `degradedStateSecrecyDeriv zetaB zetaE p` is nonnegative. -/
theorem degradedStateSecrecyDeriv_nonneg {zetaB zetaE p : ℝ}
    (hE : 0 ≤ zetaE) (hdeg : zetaE ≤ zetaB) (hp : 0 ≤ p) :
    0 ≤ degradedStateSecrecyDeriv zetaB zetaE p := by
  have hB : 0 ≤ zetaB := hE.trans hdeg
  have h1B : 0 < 1 + zetaB * p := by positivity
  have h1E : 0 < 1 + zetaE * p := by positivity
  rw [degradedStateSecrecyDeriv_eq h1B.ne' h1E.ne']
  exact div_nonneg (sub_nonneg.mpr hdeg) (mul_pos h1B h1E).le

/-- Exact common-denominator expansion of `degradedStateSecrecySecondDeriv`:
$\left(\frac{\zeta^e}{1 + \zeta^e p}\right)^2 - \left(\frac{\zeta^b}{1 + \zeta^b p}\right)^2 =
\frac{(\zeta^e)^2 - (\zeta^b)^2 + 2 \zeta^b \zeta^e p (\zeta^e - \zeta^b)}{(1 + \zeta^e p)^2 (1 +
\zeta^b p)^2}$. -/
theorem degradedStateSecrecySecondDeriv_eq {zetaB zetaE p : ℝ}
    (hB : 1 + zetaB * p ≠ 0) (hE : 1 + zetaE * p ≠ 0) :
    degradedStateSecrecySecondDeriv zetaB zetaE p =
      (zetaE ^ 2 - zetaB ^ 2 + 2 * zetaB * zetaE * p * (zetaE - zetaB)) /
        ((1 + zetaE * p) ^ 2 * (1 + zetaB * p) ^ 2) := by
  rw [degradedStateSecrecySecondDeriv_def, div_pow, div_pow,
    div_sub_div _ _ (pow_ne_zero 2 hE) (pow_ne_zero 2 hB)]; congr 1; ring

/-- Concrete witness ($\zeta^b = 2, \zeta^e = 1, p = 1$) showing that omitting the factor of `2` in
the numerator cross term $\zeta^b \zeta^e p (\zeta^e - \zeta^b)$ disagrees with
`degradedStateSecrecySecondDeriv`. -/
theorem not_eq_literalSecondDerivExpansion :
    degradedStateSecrecySecondDeriv 2 1 1 ≠
      ((1 : ℝ) ^ 2 - 2 ^ 2 + 2 * 1 * 1 * (1 - 2)) / ((1 + 1 * 1) ^ 2 * (1 + 2 * 1) ^ 2) := by
  rw [degradedStateSecrecySecondDeriv_def]; norm_num

/-- Under the strict degraded channel condition $0 \le \zeta^e < \zeta^b$ and $p \ge 0$, the second
derivative `degradedStateSecrecySecondDeriv zetaB zetaE p` is strictly negative. -/
theorem degradedStateSecrecySecondDeriv_neg {zetaB zetaE p : ℝ}
    (hE : 0 ≤ zetaE) (hdeg : zetaE < zetaB) (hp : 0 ≤ p) :
    degradedStateSecrecySecondDeriv zetaB zetaE p < 0 := by
  have hB : 0 ≤ zetaB := hE.trans hdeg.le
  have h1B : 0 < 1 + zetaB * p := by positivity
  have h1E : 0 < 1 + zetaE * p := by positivity
  rw [degradedStateSecrecySecondDeriv_eq h1B.ne' h1E.ne']
  refine div_neg_of_neg_of_pos ?_ (by positivity)
  have hsub : zetaE - zetaB < 0 := sub_neg.mpr hdeg
  have hsq : zetaE ^ 2 - zetaB ^ 2 < 0 := by nlinarith
  have hcross : 2 * zetaB * zetaE * p * (zetaE - zetaB) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) hsub.le
  linarith

/-- Under the weak degraded channel condition $0 \le \zeta^e \le \zeta^b$ and $p \ge 0$, the second
derivative `degradedStateSecrecySecondDeriv zetaB zetaE p` is nonpositive. -/
theorem degradedStateSecrecySecondDeriv_nonpos {zetaB zetaE p : ℝ}
    (hE : 0 ≤ zetaE) (hdeg : zetaE ≤ zetaB) (hp : 0 ≤ p) :
    degradedStateSecrecySecondDeriv zetaB zetaE p ≤ 0 := by
  have hB : 0 ≤ zetaB := hE.trans hdeg
  have h1B : 0 < 1 + zetaB * p := by positivity
  have h1E : 0 < 1 + zetaE * p := by positivity
  rw [degradedStateSecrecySecondDeriv_eq h1B.ne' h1E.ne']
  refine div_nonpos_of_nonpos_of_nonneg ?_ (by positivity)
  have hsub : zetaE - zetaB ≤ 0 := sub_nonpos.mpr hdeg
  have hsq : zetaE ^ 2 - zetaB ^ 2 ≤ 0 := by nlinarith
  have hcross : 2 * zetaB * zetaE * p * (zetaE - zetaB) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) hsub
  linarith

private lemma hasDerivAt_log_one_add_mul {zeta p : ℝ} (h : 1 + zeta * p ≠ 0) :
    HasDerivAt (fun x ↦ Real.log (1 + zeta * x)) (zeta / (1 + zeta * p)) p := by
  have hmul : HasDerivAt (fun x ↦ zeta * x) (zeta * 1) p := (hasDerivAt_id' p).const_mul zeta
  have hlin : HasDerivAt (fun x ↦ 1 + zeta * x) zeta p := by
    simpa only [mul_one] using hmul.const_add 1
  exact hlin.log h

/-- First derivative of `degradedStateSecrecy zetaB zetaE` at $p$ whenever $1 + \zeta^b p \neq 0$
and $1 + \zeta^e p \neq 0$. -/
theorem hasDerivAt_degradedStateSecrecy {zetaB zetaE p : ℝ}
    (hB : 1 + zetaB * p ≠ 0) (hE : 1 + zetaE * p ≠ 0) :
    HasDerivAt (degradedStateSecrecy zetaB zetaE) (degradedStateSecrecyDeriv zetaB zetaE p) p :=
  (hasDerivAt_log_one_add_mul hB).sub (hasDerivAt_log_one_add_mul hE)

private lemma hasDerivAt_div_one_add_mul {zeta p : ℝ} (h : 1 + zeta * p ≠ 0) :
    HasDerivAt (fun x ↦ zeta / (1 + zeta * x)) (-((zeta / (1 + zeta * p)) ^ 2)) p := by
  have hmul : HasDerivAt (fun x ↦ zeta * x) (zeta * 1) p := (hasDerivAt_id' p).const_mul zeta
  have hlin : HasDerivAt (fun x ↦ 1 + zeta * x) zeta p := by
    simpa only [mul_one] using hmul.const_add 1
  refine ((hasDerivAt_const p zeta).div hlin h).congr_deriv ?_
  rw [div_pow]; ring

/-- Second derivative of `degradedStateSecrecy zetaB zetaE` (i.e. first derivative of
`degradedStateSecrecyDeriv zetaB zetaE`) at $p$ whenever $1 + \zeta^b p \neq 0$ and
$1 + \zeta^e p \neq 0$. -/
theorem hasDerivAt_degradedStateSecrecyDeriv {zetaB zetaE p : ℝ}
    (hB : 1 + zetaB * p ≠ 0) (hE : 1 + zetaE * p ≠ 0) :
    HasDerivAt (degradedStateSecrecyDeriv zetaB zetaE)
      (degradedStateSecrecySecondDeriv zetaB zetaE p) p := by
  refine ((hasDerivAt_div_one_add_mul hB).sub (hasDerivAt_div_one_add_mul hE)).congr_deriv ?_
  rw [degradedStateSecrecySecondDeriv_def]; ring

/-- Continuous differentiability of `degradedStateSecrecy zetaB zetaE` on $[0, \infty)$ for
$\zeta^b, \zeta^e \ge 0$. -/
theorem continuousOn_degradedStateSecrecy {zetaB zetaE : ℝ}
    (hB : 0 ≤ zetaB) (hE : 0 ≤ zetaE) :
    ContinuousOn (degradedStateSecrecy zetaB zetaE) (Ici 0) := by
  intro p hp; rw [mem_Ici] at hp
  have h1B : 1 + zetaB * p ≠ 0 := by positivity
  have h1E : 1 + zetaE * p ≠ 0 := by positivity
  exact (hasDerivAt_degradedStateSecrecy h1B h1E).continuousAt.continuousWithinAt

/-- Under the strict degraded channel condition $0 \le \zeta^e < \zeta^b$, the single-state secrecy
rate `degradedStateSecrecy zetaB zetaE` is strictly increasing on $[0, \infty)$. -/
theorem strictMonoOn_degradedStateSecrecy {zetaB zetaE : ℝ}
    (hE : 0 ≤ zetaE) (hdeg : zetaE < zetaB) :
    StrictMonoOn (degradedStateSecrecy zetaB zetaE) (Ici 0) := by
  have hB : 0 ≤ zetaB := hE.trans hdeg.le
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) (continuousOn_degradedStateSecrecy hB hE) ?_
  intro p hp; rw [interior_Ici, mem_Ioi] at hp
  have h1B : 1 + zetaB * p ≠ 0 := by positivity
  have h1E : 1 + zetaE * p ≠ 0 := by positivity
  rw [(hasDerivAt_degradedStateSecrecy h1B h1E).deriv]
  exact degradedStateSecrecyDeriv_pos hE hdeg hp.le

/-- Under the strict degraded channel condition $0 \le \zeta^e < \zeta^b$, the first derivative
`degradedStateSecrecyDeriv zetaB zetaE` is strictly decreasing on $[0, \infty)$. -/
theorem strictAntiOn_degradedStateSecrecyDeriv {zetaB zetaE : ℝ}
    (hE : 0 ≤ zetaE) (hdeg : zetaE < zetaB) :
    StrictAntiOn (degradedStateSecrecyDeriv zetaB zetaE) (Ici 0) := by
  have hB : 0 ≤ zetaB := hE.trans hdeg.le
  have hcont : ContinuousOn (degradedStateSecrecyDeriv zetaB zetaE) (Ici 0) := by
    intro p hp; rw [mem_Ici] at hp
    have h1B : 1 + zetaB * p ≠ 0 := by positivity
    have h1E : 1 + zetaE * p ≠ 0 := by positivity
    exact (hasDerivAt_degradedStateSecrecyDeriv h1B h1E).continuousAt.continuousWithinAt
  refine strictAntiOn_of_deriv_neg (convex_Ici 0) hcont ?_
  intro p hp; rw [interior_Ici, mem_Ioi] at hp
  have h1B : 1 + zetaB * p ≠ 0 := by positivity
  have h1E : 1 + zetaE * p ≠ 0 := by positivity
  rw [(hasDerivAt_degradedStateSecrecyDeriv h1B h1E).deriv]
  exact degradedStateSecrecySecondDeriv_neg hE hdeg hp.le

/-- Under the weak degraded channel condition $0 \le \zeta^e \le \zeta^b$, the first derivative
`degradedStateSecrecyDeriv zetaB zetaE` is antitone (nonincreasing) on $[0, \infty)$. -/
theorem antitoneOn_degradedStateSecrecyDeriv {zetaB zetaE : ℝ}
    (hE : 0 ≤ zetaE) (hdeg : zetaE ≤ zetaB) :
    AntitoneOn (degradedStateSecrecyDeriv zetaB zetaE) (Ici 0) := by
  have hB : 0 ≤ zetaB := hE.trans hdeg
  have hcont : ContinuousOn (degradedStateSecrecyDeriv zetaB zetaE) (Ici 0) := by
    intro p hp; rw [mem_Ici] at hp
    have h1B : 1 + zetaB * p ≠ 0 := by positivity
    have h1E : 1 + zetaE * p ≠ 0 := by positivity
    exact (hasDerivAt_degradedStateSecrecyDeriv h1B h1E).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ (degradedStateSecrecyDeriv zetaB zetaE) (interior (Ici 0)) := by
    intro p hp; rw [interior_Ici, mem_Ioi] at hp
    have h1B : 1 + zetaB * p ≠ 0 := by positivity
    have h1E : 1 + zetaE * p ≠ 0 := by positivity
    exact (hasDerivAt_degradedStateSecrecyDeriv h1B h1E).differentiableAt.differentiableWithinAt
  refine antitoneOn_of_deriv_nonpos (convex_Ici 0) hcont hdiff ?_
  intro p hp; rw [interior_Ici, mem_Ioi] at hp
  have h1B : 1 + zetaB * p ≠ 0 := by positivity
  have h1E : 1 + zetaE * p ≠ 0 := by positivity
  rw [(hasDerivAt_degradedStateSecrecyDeriv h1B h1E).deriv]
  exact degradedStateSecrecySecondDeriv_nonpos hE hdeg hp.le

/-- Under the strict degraded channel condition $0 \le \zeta^e < \zeta^b$, the degraded single-state
secrecy rate `degradedStateSecrecy zetaB zetaE` is strictly concave on $[0, \infty)$. -/
theorem strictConcaveOn_degradedStateSecrecy {zetaB zetaE : ℝ}
    (hE : 0 ≤ zetaE) (hdeg : zetaE < zetaB) :
    StrictConcaveOn ℝ (Ici 0) (degradedStateSecrecy zetaB zetaE) := by
  have hB : 0 ≤ zetaB := hE.trans hdeg.le
  have hanti : StrictAntiOn (deriv (degradedStateSecrecy zetaB zetaE)) (interior (Ici 0)) := by
    refine (strictAntiOn_degradedStateSecrecyDeriv hE hdeg).mono interior_subset |>.congr ?_
    intro p hp; rw [interior_Ici, mem_Ioi] at hp
    have h1B : 1 + zetaB * p ≠ 0 := by positivity
    have h1E : 1 + zetaE * p ≠ 0 := by positivity
    exact (hasDerivAt_degradedStateSecrecy h1B h1E).deriv.symm
  exact hanti.strictConcaveOn_of_deriv (convex_Ici 0) (continuousOn_degradedStateSecrecy hB hE)

/-- Under the weak degraded channel condition $0 \le \zeta^e \le \zeta^b$, the degraded single-state
secrecy rate `degradedStateSecrecy zetaB zetaE` is concave on $[0, \infty)$. -/
theorem concaveOn_degradedStateSecrecy {zetaB zetaE : ℝ}
    (hE : 0 ≤ zetaE) (hdeg : zetaE ≤ zetaB) :
    ConcaveOn ℝ (Ici 0) (degradedStateSecrecy zetaB zetaE) := by
  have hB : 0 ≤ zetaB := hE.trans hdeg
  have hdiff : DifferentiableOn ℝ (degradedStateSecrecy zetaB zetaE) (interior (Ici 0)) := by
    intro p hp; rw [interior_Ici, mem_Ioi] at hp
    have h1B : 1 + zetaB * p ≠ 0 := by positivity
    have h1E : 1 + zetaE * p ≠ 0 := by positivity
    exact (hasDerivAt_degradedStateSecrecy h1B h1E).differentiableAt.differentiableWithinAt
  have hanti : AntitoneOn (deriv (degradedStateSecrecy zetaB zetaE)) (interior (Ici 0)) := by
    refine (antitoneOn_degradedStateSecrecyDeriv hE hdeg).mono interior_subset |>.congr ?_
    intro p hp; rw [interior_Ici, mem_Ioi] at hp
    have h1B : 1 + zetaB * p ≠ 0 := by positivity
    have h1E : 1 + zetaE * p ≠ 0 := by positivity
    exact (hasDerivAt_degradedStateSecrecy h1B h1E).deriv.symm
  exact hanti.concaveOn_of_deriv (convex_Ici 0) (continuousOn_degradedStateSecrecy hB hE) hdiff

/-- Under the strict degraded channel condition $0 \le \zeta^e < \zeta^b$, the truncated
single-state secrecy rate `singleStateSecrecy zetaB zetaE` is strictly concave on $[0, \infty)$. -/
theorem strictConcaveOn_singleStateSecrecy {zetaB zetaE : ℝ}
    (hE : 0 ≤ zetaE) (hdeg : zetaE < zetaB) :
    StrictConcaveOn ℝ (Ici 0) (singleStateSecrecy zetaB zetaE) := by
  refine (strictConcaveOn_degradedStateSecrecy hE hdeg).congr ?_
  intro p hp; exact (singleStateSecrecy_eq_degradedStateSecrecy hE hdeg.le hp).symm

/-- For **all** nonnegative SINR coefficients $\zeta^b, \zeta^e \ge 0$ (whether degraded or not),
the truncated single-state secrecy utility
$p \mapsto [\log(1 + \zeta^b p) - \log(1 + \zeta^e p)]^+$ is concave on $[0, \infty)$. -/
theorem concaveOn_singleStateSecrecy {zetaB zetaE : ℝ}
    (hB : 0 ≤ zetaB) (hE : 0 ≤ zetaE) :
    ConcaveOn ℝ (Ici 0) (singleStateSecrecy zetaB zetaE) := by
  rcases le_total zetaE zetaB with hdeg | hndeg
  · refine (concaveOn_degradedStateSecrecy hE hdeg).congr ?_
    intro p hp; exact (singleStateSecrecy_eq_degradedStateSecrecy hE hdeg hp).symm
  · refine (concaveOn_const (0 : ℝ) (convex_Ici 0)).congr ?_
    intro p hp; exact (singleStateSecrecy_eq_zero_of_le hB hndeg hp).symm

end SingleStateCalculus

end Papers.arxiv_2306_09209
