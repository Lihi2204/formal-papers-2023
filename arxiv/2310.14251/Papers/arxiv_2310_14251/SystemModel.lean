module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianchao Zheng, Tuo Wu, Xiazhi Lai, Cunhua
   Pan, Maged Elkashlan, Kai-Kit Wong, "FAS-assisted NOMA Short-Packet Communication Systems",
   arXiv:2310.14251 (v1), https://arxiv.org/abs/2310.14251. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.GaussianTail.MillsRatio
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Finset.Lattice.Fold

import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# FAS-Assisted NOMA Short-Packet System Model and Polyanskiy BLER

This module formalizes under standard Lean axioms the fluid antenna system (FAS) port-selection
model, downlink non-orthogonal multiple access (NOMA) received signals, instantaneous SINR/SNR
expressions, and Polyanskiy finite-blocklength block error rate (BLER) from Section 2 of
Zheng et al., "FAS-assisted NOMA Short-Packet Communication Systems" (`arXiv:2310.14251v1`).

## Main declarations

- Port selection and NOMA received signals: `fasChannelGain`, `receivedSignal`, `sinrCE`, `snrCC`,
  with monotonicity, threshold-equivalence (`snrCC_lt_iff`, `sinrCE_lt_iff`), upper-bound
  (`sinrCE_lt_div`), continuity, and measurability lemmas.
- Polyanskiy finite-blocklength BLER: `shannonCapacity`, `channelDispersion`, `polyanskiyBLER`,
  `cuTotalBLER`, together with positivity/unit-interval bounds, measurability, strict decrease on
  `(0, ∞)` (`strictAntiOn_polyanskiyBLER`), and boundary limits (`tendsto_polyanskiyBLER_atTop`,
  `tendsto_polyanskiyBLER_nhdsGT_zero`).

## Source correspondence

`CL2023-FAS-URLLC-v2.tex` (Section 2):
- Eqs. `\eqref{q3}`–`\eqref{q4}`: `receivedSignal`, `receivedSignal_def`.
- Eqs. `\eqref{q7}`–`\eqref{q8}`: `fasChannelGain`, `fasChannelGain_def`.
- Eqs. `\eqref{q9}`, `\eqref{q14}`, `\eqref{q17}`: `sinrCE`, `snrCC`, `sinrCE_lt_iff`,
  `snrCC_lt_iff`.
- Eqs. `\eqref{q10}`–`\eqref{q13}`, `\eqref{q15}`, `\eqref{q16}`, `\eqref{q18}`:
  `shannonCapacity`, `channelDispersion`, `polyanskiyBLER`, `cuTotalBLER`.

## Formalization notes

None in Section 2.
-/

public section

noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace Papers.arxiv_2310_14251

/-! ### FAS Port Selection -/

/-- Optimal fluid-antenna channel magnitude across `N` preset ports:
$\max_{n \in \{1,\dots,N\}} |g_n|$. -/
def fasChannelGain {N : ℕ} [NeZero N] (g : Fin N → ℂ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun n ↦ ‖g n‖)

/-- Defining formula for `fasChannelGain`. -/
theorem fasChannelGain_def {N : ℕ} [NeZero N] (g : Fin N → ℂ) :
    fasChannelGain g = Finset.univ.sup' Finset.univ_nonempty (fun n ↦ ‖g n‖) := by
  rfl

/-- The FAS channel gain is always nonnegative. -/
theorem fasChannelGain_nonneg {N : ℕ} [NeZero N] (g : Fin N → ℂ) :
    0 ≤ fasChannelGain g := by
  rw [fasChannelGain_def]
  exact le_trans (norm_nonneg (g 0)) (Finset.le_sup' (fun n ↦ ‖g n‖) (Finset.mem_univ 0))

/-- Each port's channel magnitude is bounded above by the FAS channel gain. -/
theorem norm_le_fasChannelGain {N : ℕ} [NeZero N] (g : Fin N → ℂ) (n : Fin N) :
    ‖g n‖ ≤ fasChannelGain g := by
  rw [fasChannelGain_def]
  exact Finset.le_sup' (fun k ↦ ‖g k‖) (Finset.mem_univ n)

/-- Equivalence characterizing `fasChannelGain g ≤ r` via portwise bounds. -/
theorem fasChannelGain_le_iff {N : ℕ} [NeZero N] (g : Fin N → ℂ) (r : ℝ) :
    fasChannelGain g ≤ r ↔ ∀ n : Fin N, ‖g n‖ ≤ r := by
  rw [fasChannelGain_def, Finset.sup'_le_iff]
  simp

/-- Equivalence characterizing `fasChannelGain g < r` via strict portwise bounds for any
$r \in \mathbb{R}$. -/
theorem fasChannelGain_lt_iff {N : ℕ} [NeZero N] (g : Fin N → ℂ) (r : ℝ) :
    fasChannelGain g < r ↔ ∀ n : Fin N, ‖g n‖ < r := by
  rw [fasChannelGain_def, Finset.sup'_lt_iff]
  simp

/-- Continuity of `fasChannelGain` as a function of the port channel vector. -/
@[fun_prop]
theorem continuous_fasChannelGain {N : ℕ} [NeZero N] :
    Continuous (fasChannelGain (N := N)) := by
  have h : (fasChannelGain (N := N)) =
      fun g : Fin N → ℂ ↦ Finset.univ.sup' Finset.univ_nonempty (fun n ↦ ‖g n‖) :=
    funext fasChannelGain_def
  rw [h]
  exact Continuous.finset_sup'_apply Finset.univ_nonempty fun n _ ↦ (continuous_apply n).norm

/-- Borel measurability of `fasChannelGain`. -/
@[fun_prop]
theorem measurable_fasChannelGain {N : ℕ} [NeZero N] :
    Measurable (fasChannelGain (N := N)) :=
  continuous_fasChannelGain.measurable

/-! ### Received Signals and NOMA SINR / SNR -/

/-- Baseband NOMA signal received at port `n` for a user at distance `d` with path-loss
exponent `a`, power-allocation factors `αc` and `αe`, transmit power `P`, unit-power information
symbols `sc` and `se`, port channel vector `g`, and additive noise `z`. -/
def receivedSignal {N : ℕ} (g : Fin N → ℂ) (d a αc αe P : ℝ) (sc se : ℂ) (z : Fin N → ℂ)
    (n : Fin N) : ℂ :=
  g n * ((d ^ (-a / 2) : ℝ) : ℂ) *
    (((Real.sqrt (αc * P) : ℝ) : ℂ) * sc + ((Real.sqrt (αe * P) : ℝ) : ℂ) * se) + z n

/-- Defining formula for `receivedSignal`. -/
theorem receivedSignal_def {N : ℕ} (g : Fin N → ℂ) (d a αc αe P : ℝ) (sc se : ℂ)
    (z : Fin N → ℂ) (n : Fin N) :
    receivedSignal g d a αc αe P sc se z n =
      g n * ((d ^ (-a / 2) : ℝ) : ℂ) *
        (((Real.sqrt (αc * P) : ℝ) : ℂ) * sc + ((Real.sqrt (αe * P) : ℝ) : ℂ) * se) + z n := by
  rfl

/-- Instantaneous SINR for decoding the cell-edge symbol $s_e$ while treating $s_c$ as
interference, at distance `d`, path-loss exponent `a`, power-allocation weights `αc`, `αe`, and
transmit-SNR `ρ = P / δ²`. -/
def sinrCE (αc αe ρ d a : ℝ) {N : ℕ} [NeZero N] (g : Fin N → ℂ) : ℝ :=
  (αe * ρ * d ^ (-a) * fasChannelGain g ^ 2) /
    (αc * ρ * d ^ (-a) * fasChannelGain g ^ 2 + 1)

/-- Defining formula for `sinrCE`. -/
theorem sinrCE_def (αc αe ρ d a : ℝ) {N : ℕ} [NeZero N] (g : Fin N → ℂ) :
    sinrCE αc αe ρ d a g =
      (αe * ρ * d ^ (-a) * fasChannelGain g ^ 2) /
        (αc * ρ * d ^ (-a) * fasChannelGain g ^ 2 + 1) := by
  rfl

/-- Instantaneous SNR at the central user for decoding $s_c$ after successive interference
cancellation of $s_e$. -/
def snrCC (αc ρ d a : ℝ) {N : ℕ} [NeZero N] (g : Fin N → ℂ) : ℝ :=
  αc * ρ * d ^ (-a) * fasChannelGain g ^ 2

/-- Defining formula for `snrCC`. -/
theorem snrCC_def (αc ρ d a : ℝ) {N : ℕ} [NeZero N] (g : Fin N → ℂ) :
    snrCC αc ρ d a g = αc * ρ * d ^ (-a) * fasChannelGain g ^ 2 := by
  rfl

/-- Nonnegativity of `snrCC` under nonnegative parameters. -/
theorem snrCC_nonneg {αc ρ d a : ℝ} (hαc : 0 ≤ αc) (hρ : 0 ≤ ρ) (hd : 0 ≤ d)
    {N : ℕ} [NeZero N] (g : Fin N → ℂ) :
    0 ≤ snrCC αc ρ d a g := by
  rw [snrCC_def]
  have hr : 0 ≤ d ^ (-a) := Real.rpow_nonneg hd (-a)
  positivity

/-- Nonnegativity of `sinrCE` under nonnegative parameters. -/
theorem sinrCE_nonneg {αc αe ρ d a : ℝ} (hαc : 0 ≤ αc) (hαe : 0 ≤ αe) (hρ : 0 ≤ ρ) (hd : 0 ≤ d)
    {N : ℕ} [NeZero N] (g : Fin N → ℂ) :
    0 ≤ sinrCE αc αe ρ d a g := by
  rw [sinrCE_def]
  have hr : 0 ≤ d ^ (-a) := Real.rpow_nonneg hd (-a)
  positivity

/-- The instantaneous SINR `sinrCE` is strictly bounded above by $\alpha_e / \alpha_c$. -/
theorem sinrCE_lt_div {αc αe ρ d a : ℝ} (hαc : 0 < αc) (hαe : 0 < αe) (hρ : 0 ≤ ρ) (hd : 0 < d)
    {N : ℕ} [NeZero N] (g : Fin N → ℂ) :
    sinrCE αc αe ρ d a g < αe / αc := by
  rw [sinrCE_def]
  have hr : 0 ≤ d ^ (-a) := (Real.rpow_pos_of_pos hd (-a)).le
  have hden : 0 < αc * ρ * d ^ (-a) * fasChannelGain g ^ 2 + 1 := by positivity
  rw [div_lt_div_iff₀ hden hαc]
  nlinarith

/-- Whenever $\alpha_e / \alpha_c \le \tau$, the event `sinrCE ... g < τ` holds identically. -/
theorem sinrCE_lt_of_div_le {αc αe ρ d a τ : ℝ} (hαc : 0 < αc) (hαe : 0 < αe) (hρ : 0 ≤ ρ)
    (hd : 0 < d) (hτ : αe / αc ≤ τ) {N : ℕ} [NeZero N] (g : Fin N → ℂ) :
    sinrCE αc αe ρ d a g < τ :=
  (sinrCE_lt_div hαc hαe hρ hd g).trans_le hτ

/-- Threshold equivalence reducing `snrCC < τ` to a bound on `fasChannelGain`. -/
theorem snrCC_lt_iff {αc ρ d a τ : ℝ} (hαc : 0 < αc) (hρ : 0 < ρ) (hd : 0 < d) (hτ : 0 ≤ τ)
    {N : ℕ} [NeZero N] (g : Fin N → ℂ) :
    snrCC αc ρ d a g < τ ↔ fasChannelGain g < Real.sqrt (d ^ a * τ / (αc * ρ)) := by
  rw [snrCC_def]
  have hda : 0 < d ^ a := Real.rpow_pos_of_pos hd a
  have hneg : d ^ (-a) = (d ^ a)⁻¹ := Real.rpow_neg hd.le a
  have hg : 0 ≤ fasChannelGain g := fasChannelGain_nonneg g
  have hrad : 0 ≤ d ^ a * τ / (αc * ρ) := by positivity
  have hsq : αc * ρ * d ^ (-a) * fasChannelGain g ^ 2 < τ ↔
      fasChannelGain g ^ 2 < d ^ a * τ / (αc * ρ) := by
    rw [hneg]
    have hcoeff : 0 < αc * ρ * (d ^ a)⁻¹ := by positivity
    rw [← lt_div_iff₀' hcoeff,
      show τ / (αc * ρ * (d ^ a)⁻¹) = d ^ a * τ / (αc * ρ) by field_simp [hda.ne', hαc.ne', hρ.ne']]
  rw [hsq]
  constructor
  · intro h
    exact Real.lt_sqrt_of_sq_lt h
  · intro h
    have hs : 0 ≤ Real.sqrt (d ^ a * τ / (αc * ρ)) := Real.sqrt_nonneg _
    calc
      fasChannelGain g ^ 2 < (Real.sqrt (d ^ a * τ / (αc * ρ))) ^ 2 := by nlinarith
      _ = d ^ a * τ / (αc * ρ) := Real.sq_sqrt hrad

/-- Threshold equivalence reducing `sinrCE < τ` (for $0 \le \tau < \alpha_e / \alpha_c$) to a
bound on `fasChannelGain`. -/
theorem sinrCE_lt_iff {αc αe ρ d a τ : ℝ} (hαc : 0 < αc) (_hαe : 0 < αe) (hρ : 0 < ρ)
    (hd : 0 < d) (hτ0 : 0 ≤ τ) (hτ1 : τ < αe / αc) {N : ℕ} [NeZero N] (g : Fin N → ℂ) :
    sinrCE αc αe ρ d a g < τ ↔
      fasChannelGain g < Real.sqrt (d ^ a * τ / ((αe - αc * τ) * ρ)) := by
  rw [sinrCE_def]
  have hda : 0 < d ^ a := Real.rpow_pos_of_pos hd a
  have hneg : d ^ (-a) = (d ^ a)⁻¹ := Real.rpow_neg hd.le a
  have hdiff : 0 < αe - αc * τ := by
    have := (lt_div_iff₀ hαc).mp hτ1
    linarith
  have hg : 0 ≤ fasChannelGain g := fasChannelGain_nonneg g
  have hrad : 0 ≤ d ^ a * τ / ((αe - αc * τ) * ρ) := by positivity
  have hden : 0 < αc * ρ * d ^ (-a) * fasChannelGain g ^ 2 + 1 := by
    have : 0 ≤ d ^ (-a) := (Real.rpow_pos_of_pos hd (-a)).le
    positivity
  have hsq : (αe * ρ * d ^ (-a) * fasChannelGain g ^ 2) /
      (αc * ρ * d ^ (-a) * fasChannelGain g ^ 2 + 1) < τ ↔
      fasChannelGain g ^ 2 < d ^ a * τ / ((αe - αc * τ) * ρ) := by
    rw [div_lt_iff₀ hden, hneg]
    have hcoeff : 0 < (αe - αc * τ) * ρ * (d ^ a)⁻¹ := by positivity
    have hrew : αe * ρ * (d ^ a)⁻¹ * fasChannelGain g ^ 2 <
        τ * (αc * ρ * (d ^ a)⁻¹ * fasChannelGain g ^ 2 + 1) ↔
        ((αe - αc * τ) * ρ * (d ^ a)⁻¹) * fasChannelGain g ^ 2 < τ := by
      constructor
      · intro h
        linarith
      · intro h
        linarith
    rw [hrew, ← lt_div_iff₀' hcoeff,
      show τ / ((αe - αc * τ) * ρ * (d ^ a)⁻¹) = d ^ a * τ / ((αe - αc * τ) * ρ) by
        field_simp [hda.ne', hdiff.ne', hρ.ne']]
  rw [hsq]
  constructor
  · intro h
    exact Real.lt_sqrt_of_sq_lt h
  · intro h
    calc
      fasChannelGain g ^ 2 < (Real.sqrt (d ^ a * τ / ((αe - αc * τ) * ρ))) ^ 2 := by nlinarith
      _ = d ^ a * τ / ((αe - αc * τ) * ρ) := Real.sq_sqrt hrad

/-- Continuity of `snrCC` in the port channel vector. -/
@[fun_prop]
theorem continuous_snrCC (αc ρ d a : ℝ) {N : ℕ} [NeZero N] :
    Continuous (snrCC αc ρ d a (N := N)) := by
  have h : snrCC αc ρ d a (N := N) =
      fun g : Fin N → ℂ ↦ αc * ρ * d ^ (-a) * fasChannelGain g ^ 2 :=
    funext (snrCC_def αc ρ d a)
  rw [h]
  fun_prop

/-- Measurability of `snrCC` in the port channel vector. -/
@[fun_prop]
theorem measurable_snrCC (αc ρ d a : ℝ) {N : ℕ} [NeZero N] :
    Measurable (snrCC αc ρ d a (N := N)) :=
  (continuous_snrCC αc ρ d a).measurable

/-- Continuity of `sinrCE` in the port channel vector under nonnegative parameters. -/
theorem continuous_sinrCE {αc αe ρ d a : ℝ} (hαc : 0 ≤ αc) (hρ : 0 ≤ ρ) (hd : 0 ≤ d)
    {N : ℕ} [NeZero N] :
    Continuous (sinrCE αc αe ρ d a (N := N)) := by
  have h : sinrCE αc αe ρ d a (N := N) = fun g : Fin N → ℂ ↦
      (αe * ρ * d ^ (-a) * fasChannelGain g ^ 2) /
        (αc * ρ * d ^ (-a) * fasChannelGain g ^ 2 + 1) :=
    funext (sinrCE_def αc αe ρ d a)
  rw [h]
  refine Continuous.div (by fun_prop) (by fun_prop) fun g ↦ ?_
  have hr : 0 ≤ d ^ (-a) := Real.rpow_nonneg hd (-a)
  positivity

/-- Measurability of `sinrCE` in the port channel vector. -/
@[fun_prop]
theorem measurable_sinrCE (αc αe ρ d a : ℝ) {N : ℕ} [NeZero N] :
    Measurable (sinrCE αc αe ρ d a (N := N)) := by
  have h : sinrCE αc αe ρ d a (N := N) = fun g : Fin N → ℂ ↦
      (αe * ρ * d ^ (-a) * fasChannelGain g ^ 2) /
        (αc * ρ * d ^ (-a) * fasChannelGain g ^ 2 + 1) :=
    funext (sinrCE_def αc αe ρ d a)
  rw [h]
  fun_prop

/-! ### Polyanskiy Finite-Blocklength BLER -/

/-- Shannon capacity $C(\gamma) = \log_2(1 + \gamma)$ in bits per channel use. -/
def shannonCapacity (γ : ℝ) : ℝ :=
  Real.logb 2 (1 + γ)

/-- Defining formula for `shannonCapacity`. -/
theorem shannonCapacity_def (γ : ℝ) :
    shannonCapacity γ = Real.logb 2 (1 + γ) := by
  rfl

/-- Channel dispersion $V(\gamma) = (\log_2 e)^2 (1 - (1 + \gamma)^{-2})$. -/
def channelDispersion (γ : ℝ) : ℝ :=
  (Real.logb 2 (Real.exp 1)) ^ 2 * (1 - (1 + γ) ^ (-2 : ℤ))

/-- Defining formula for `channelDispersion`. -/
theorem channelDispersion_def (γ : ℝ) :
    channelDispersion γ = (Real.logb 2 (Real.exp 1)) ^ 2 * (1 - (1 + γ) ^ (-2 : ℤ)) := by
  rfl

/-- Polyanskiy finite-blocklength normal-approximation BLER for instantaneous SINR/SNR `γ`,
information bit count `Nb`, and blocklength `L`. -/
def polyanskiyBLER (γ : ℝ) (Nb L : ℕ) : ℝ :=
  ProbabilityTheory.gaussianQ
    ((shannonCapacity γ - (Nb : ℝ) / L) / Real.sqrt (channelDispersion γ / L))

/-- Defining formula for `polyanskiyBLER`. -/
theorem polyanskiyBLER_def (γ : ℝ) (Nb L : ℕ) :
    polyanskiyBLER γ Nb L = ProbabilityTheory.gaussianQ
      ((shannonCapacity γ - (Nb : ℝ) / L) / Real.sqrt (channelDispersion γ / L)) := by
  rfl

/-- Total BLER at the central user via successive interference cancellation:
$\epsilon_c = \epsilon_{ce} + (1 - \epsilon_{ce}) \epsilon_{cc}$. -/
def cuTotalBLER (εce εcc : ℝ) : ℝ :=
  εce + (1 - εce) * εcc

/-- Defining formula for `cuTotalBLER`. -/
theorem cuTotalBLER_def (εce εcc : ℝ) :
    cuTotalBLER εce εcc = εce + (1 - εce) * εcc := by
  rfl

/-- Nonnegativity of `shannonCapacity` for $\gamma \ge 0$. -/
theorem shannonCapacity_nonneg {γ : ℝ} (hγ : 0 ≤ γ) : 0 ≤ shannonCapacity γ := by
  rw [shannonCapacity_def]
  exact Real.logb_nonneg one_lt_two (by linarith)

/-- Strict positivity of `shannonCapacity` for $\gamma > 0$. -/
theorem shannonCapacity_pos {γ : ℝ} (hγ : 0 < γ) : 0 < shannonCapacity γ := by
  rw [shannonCapacity_def]
  exact Real.logb_pos one_lt_two (by linarith)

/-- Strict positivity of `channelDispersion` for $\gamma > 0$. -/
theorem channelDispersion_pos {γ : ℝ} (hγ : 0 < γ) : 0 < channelDispersion γ := by
  rw [channelDispersion_def]
  have hlog : 0 < Real.logb 2 (Real.exp 1) :=
    Real.logb_pos one_lt_two (Real.one_lt_exp_iff.mpr one_pos)
  have hgt : 1 < 1 + γ := by linarith
  have hsq : 1 < (1 + γ) ^ (2 : ℕ) := one_lt_pow₀ hgt (by norm_num)
  have hinv : (1 + γ) ^ (-2 : ℤ) < 1 := by
    rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast]
    exact inv_lt_one_of_one_lt₀ hsq
  exact mul_pos (sq_pos_of_pos hlog) (sub_pos.mpr hinv)

/-- Nonnegativity of `channelDispersion` for $\gamma \ge 0$. -/
theorem channelDispersion_nonneg {γ : ℝ} (hγ : 0 ≤ γ) : 0 ≤ channelDispersion γ := by
  rcases eq_or_lt_of_le hγ with rfl | hpos
  · rw [channelDispersion_def, add_zero, one_zpow, sub_self, mul_zero]
  · exact (channelDispersion_pos hpos).le

/-- Strict positivity of `polyanskiyBLER` on $\mathbb{R}$. -/
theorem polyanskiyBLER_pos (γ : ℝ) (Nb L : ℕ) : 0 < polyanskiyBLER γ Nb L := by
  rw [polyanskiyBLER_def]
  exact ProbabilityTheory.gaussianQ_pos _

/-- Nonnegativity of `polyanskiyBLER` on $\mathbb{R}$. -/
theorem polyanskiyBLER_nonneg (γ : ℝ) (Nb L : ℕ) : 0 ≤ polyanskiyBLER γ Nb L :=
  (polyanskiyBLER_pos γ Nb L).le

/-- `polyanskiyBLER` is strictly bounded above by $1$ on $\mathbb{R}$. -/
theorem polyanskiyBLER_lt_one (γ : ℝ) (Nb L : ℕ) : polyanskiyBLER γ Nb L < 1 := by
  rw [polyanskiyBLER_def]
  exact ProbabilityTheory.gaussianQ_lt_one _

/-- `polyanskiyBLER` is bounded above by $1$ on $\mathbb{R}$. -/
theorem polyanskiyBLER_le_one (γ : ℝ) (Nb L : ℕ) : polyanskiyBLER γ Nb L ≤ 1 :=
  (polyanskiyBLER_lt_one γ Nb L).le

/-- Borel measurability of `shannonCapacity`. -/
@[fun_prop]
theorem measurable_shannonCapacity : Measurable shannonCapacity := by
  have h : shannonCapacity = fun γ : ℝ ↦ Real.log (1 + γ) / Real.log 2 := by
    ext γ
    rw [shannonCapacity_def, Real.logb]
  rw [h]
  exact (Real.measurable_log.comp (measurable_const.add measurable_id)).div_const _

/-- Borel measurability of `channelDispersion`. -/
@[fun_prop]
theorem measurable_channelDispersion : Measurable channelDispersion := by
  have h : channelDispersion = fun γ : ℝ ↦
      (Real.logb 2 (Real.exp 1)) ^ 2 * (1 - (1 + γ) ^ (-2 : ℤ)) :=
    funext channelDispersion_def
  rw [h]
  exact measurable_const.mul
    (measurable_const.sub ((measurable_const.add measurable_id).pow_const (-2 : ℤ)))

/-- Borel measurability of `polyanskiyBLER` in the instantaneous SINR/SNR argument. -/
@[fun_prop]
theorem measurable_polyanskiyBLER (Nb L : ℕ) :
    Measurable (fun γ ↦ polyanskiyBLER γ Nb L) := by
  have h : (fun γ ↦ polyanskiyBLER γ Nb L) = fun γ ↦ ProbabilityTheory.gaussianQ
      ((shannonCapacity γ - (Nb : ℝ) / L) / Real.sqrt (channelDispersion γ / L)) :=
    funext fun γ ↦ polyanskiyBLER_def γ Nb L
  rw [h]
  refine ProbabilityTheory.continuous_gaussianQ.measurable.comp ?_
  exact (measurable_shannonCapacity.sub measurable_const).div
    (Real.continuous_sqrt.measurable.comp (measurable_channelDispersion.div_const _))

private lemma logb_two_exp_one_eq : Real.logb 2 (Real.exp 1) = (Real.log 2)⁻¹ := by
  rw [Real.logb, Real.log_exp, one_div]

private lemma polyanskiyZ_eq {Nb L : ℕ} (hL : 0 < L) {γ : ℝ} (hγ : 0 < γ) :
    (shannonCapacity γ - (Nb : ℝ) / L) / Real.sqrt (channelDispersion γ / L) =
      Real.sqrt L *
        ((Real.log (1 + γ) - ((Nb : ℝ) / L) * Real.log 2) /
          Real.sqrt (1 - (1 + γ) ^ (-2 : ℤ))) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have h1g : 1 < 1 + γ := by linarith
  have hw : 0 < 1 - (1 + γ) ^ (-2 : ℤ) := by
    have hsq : 1 < (1 + γ) ^ (2 : ℕ) := one_lt_pow₀ h1g (by norm_num)
    rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast]
    exact sub_pos.mpr (inv_lt_one_of_one_lt₀ hsq)
  have hdisp : Real.sqrt (channelDispersion γ / L) =
      (Real.log 2)⁻¹ * Real.sqrt (1 - (1 + γ) ^ (-2 : ℤ)) / Real.sqrt L := by
    rw [channelDispersion_def, logb_two_exp_one_eq, mul_div_assoc,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_pos.mpr hl2).le,
      Real.sqrt_div hw.le L, mul_div_assoc]
  rw [shannonCapacity_def, Real.logb, hdisp]
  field_simp [hl2.ne', (Real.sqrt_pos.mpr hL_pos).ne', (Real.sqrt_pos.mpr hw).ne']

private lemma hasDerivAt_polyanskiyZ_reduced {c : ℝ} {γ : ℝ} (hγ : 0 < γ) :
    HasDerivAt
      (fun t ↦ (Real.log (1 + t) - c) / Real.sqrt (1 - (1 + t) ^ (-2 : ℤ)))
      (((1 + γ)⁻¹ * Real.sqrt (1 - (1 + γ) ^ (-2 : ℤ)) -
          (Real.log (1 + γ) - c) *
            ((1 + γ) ^ (-3 : ℤ) / Real.sqrt (1 - (1 + γ) ^ (-2 : ℤ)))) /
        (Real.sqrt (1 - (1 + γ) ^ (-2 : ℤ))) ^ 2)
      γ := by
  have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 γ := by
    simpa using (hasDerivAt_id' γ).const_add 1
  have h1_pos : 0 < 1 + γ := by linarith
  have hw : 0 < 1 - (1 + γ) ^ (-2 : ℤ) := by
    have hsq : 1 < (1 + γ) ^ (2 : ℕ) := one_lt_pow₀ (by linarith : 1 < 1 + γ) (by norm_num)
    rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast]
    exact sub_pos.mpr (inv_lt_one_of_one_lt₀ hsq)
  have hlog : HasDerivAt (fun t ↦ Real.log (1 + t) - c) ((1 + γ)⁻¹) γ := by
    have hl := (Real.hasDerivAt_log h1_pos.ne').comp γ h1
    simpa using hl.sub_const c
  have hzpow : HasDerivAt (fun t ↦ (1 + t) ^ (-2 : ℤ))
      ((-2 : ℤ) * (1 + γ) ^ (-3 : ℤ)) γ := by
    have hz := (hasDerivAt_zpow (-2 : ℤ) (1 + γ) (Or.inl h1_pos.ne')).comp γ h1
    simpa [Function.comp_def, show (-2 : ℤ) - 1 = -3 by norm_num] using hz
  have hsub : HasDerivAt (fun t ↦ 1 - (1 + t) ^ (-2 : ℤ)) (2 * (1 + γ) ^ (-3 : ℤ)) γ := by
    convert (hasDerivAt_const γ (1 : ℝ)).sub hzpow using 1
    push_cast
    ring
  have hsqrt : HasDerivAt (fun t ↦ Real.sqrt (1 - (1 + t) ^ (-2 : ℤ)))
      ((1 + γ) ^ (-3 : ℤ) / Real.sqrt (1 - (1 + γ) ^ (-2 : ℤ))) γ := by
    convert hsub.sqrt hw.ne' using 1
    ring
  exact hlog.div hsqrt (Real.sqrt_pos.mpr hw).ne'

private lemma hasDerivAt_polyanskiyZ {Nb L : ℕ} (hL : 0 < L) {γ : ℝ} (hγ : 0 < γ) :
    HasDerivAt
      (fun t ↦ (shannonCapacity t - (Nb : ℝ) / L) / Real.sqrt (channelDispersion t / L))
      (Real.sqrt L *
        (((1 + γ)⁻¹ * Real.sqrt (1 - (1 + γ) ^ (-2 : ℤ)) -
            (Real.log (1 + γ) - ((Nb : ℝ) / L) * Real.log 2) *
              ((1 + γ) ^ (-3 : ℤ) / Real.sqrt (1 - (1 + γ) ^ (-2 : ℤ)))) /
          (Real.sqrt (1 - (1 + γ) ^ (-2 : ℤ))) ^ 2))
      γ := by
  have hd := (hasDerivAt_polyanskiyZ_reduced (c := ((Nb : ℝ) / L) * Real.log 2) hγ).const_mul
    (Real.sqrt L)
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioi.eventually_mem hγ] with t ht
  exact polyanskiyZ_eq hL ht

/-- Continuity of `polyanskiyBLER` on $(0, \infty)$ for positive blocklength `L`. -/
theorem continuousOn_polyanskiyBLER {Nb L : ℕ} (hL : 0 < L) :
    ContinuousOn (fun γ ↦ polyanskiyBLER γ Nb L) (Set.Ioi 0) := by
  intro γ hγ
  have hd := (ProbabilityTheory.hasDerivAt_gaussianQ
    ((shannonCapacity γ - (Nb : ℝ) / L) / Real.sqrt (channelDispersion γ / L))).comp γ
    (hasDerivAt_polyanskiyZ (Nb := Nb) hL hγ)
  exact hd.continuousAt.continuousWithinAt

/-- Strict decrease of `polyanskiyBLER` with respect to SNR/SINR $\gamma \in (0, \infty)$ for
positive packet size `Nb` and blocklength `L`. -/
theorem strictAntiOn_polyanskiyBLER {Nb L : ℕ} (hNb : 0 < Nb) (hL : 0 < L) :
    StrictAntiOn (fun γ ↦ polyanskiyBLER γ Nb L) (Set.Ioi 0) := by
  let z : ℝ → ℝ := fun γ ↦
    (shannonCapacity γ - (Nb : ℝ) / L) / Real.sqrt (channelDispersion γ / L)
  have hz_cont : ContinuousOn z (Set.Ioi 0) := fun γ hγ ↦
    (hasDerivAt_polyanskiyZ (Nb := Nb) hL hγ).continuousAt.continuousWithinAt
  have hz_mono : StrictMonoOn z (Set.Ioi 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioi 0) hz_cont fun γ hγ ↦ ?_
    rw [interior_Ioi, Set.mem_Ioi] at hγ
    rw [(hasDerivAt_polyanskiyZ (Nb := Nb) hL hγ).deriv]
    set s : ℝ := Real.sqrt (1 - (1 + γ) ^ (-2 : ℤ))
    have hL_pos : 0 < Real.sqrt L := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hL)
    have h1g : 1 < 1 + γ := by linarith
    have hw : 0 < 1 - (1 + γ) ^ (-2 : ℤ) := by
      have hsq : 1 < (1 + γ) ^ (2 : ℕ) := one_lt_pow₀ h1g (by norm_num)
      rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast]
      exact sub_pos.mpr (inv_lt_one_of_one_lt₀ hsq)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hw
    have hs_sq : s ^ 2 = 1 - (1 + γ) ^ (-2 : ℤ) := Real.sq_sqrt hw.le
    have h1g_pos : 0 < 1 + γ := by linarith
    have hc_pos : 0 < ((Nb : ℝ) / L) * Real.log 2 := by
      have hNb_pos : (0 : ℝ) < Nb := Nat.cast_pos.mpr hNb
      have hLp : (0 : ℝ) < L := Nat.cast_pos.mpr hL
      have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
      positivity
    have hlog_le : Real.log (1 + γ) ≤ γ := by
      simpa using Real.log_le_sub_one_of_pos h1g_pos
    have hgap : 0 < (1 + γ) ^ 2 - 1 - (Real.log (1 + γ) - ((Nb : ℝ) / L) * Real.log 2) := by
      have hquad : γ < (1 + γ) ^ 2 - 1 := by nlinarith
      linarith
    have hzpow3 : (1 + γ) ^ 3 * (1 + γ) ^ (-3 : ℤ) = 1 := by
      rw [← zpow_natCast (1 + γ) 3, ← zpow_add₀ h1g_pos.ne']
      norm_num
    have hpow2 : (1 + γ) ^ 3 * (1 + γ)⁻¹ * s ^ 2 = (1 + γ) ^ 2 - 1 := by
      rw [hs_sq, show (1 + γ) ^ 3 * (1 + γ)⁻¹ =
          (1 + γ) ^ 2 * ((1 + γ) * (1 + γ)⁻¹) by ring,
        mul_inv_cancel₀ h1g_pos.ne', mul_one, mul_sub, mul_one,
        ← zpow_natCast (1 + γ) 2, ← zpow_add₀ h1g_pos.ne']
      norm_num
    have hnum : 0 < (1 + γ)⁻¹ * s -
        (Real.log (1 + γ) - ((Nb : ℝ) / L) * Real.log 2) * ((1 + γ) ^ (-3 : ℤ) / s) := by
      have hprod : 0 < (1 + γ) ^ 3 * s * ((1 + γ)⁻¹ * s -
          (Real.log (1 + γ) - ((Nb : ℝ) / L) * Real.log 2) * ((1 + γ) ^ (-3 : ℤ) / s)) := by
        calc
          (1 + γ) ^ 3 * s * ((1 + γ)⁻¹ * s -
              (Real.log (1 + γ) - ((Nb : ℝ) / L) * Real.log 2) * ((1 + γ) ^ (-3 : ℤ) / s)) =
            (1 + γ) ^ 3 * (1 + γ)⁻¹ * s ^ 2 -
              (Real.log (1 + γ) - ((Nb : ℝ) / L) * Real.log 2) *
                ((1 + γ) ^ 3 * (1 + γ) ^ (-3 : ℤ)) * (s / s) := by ring
          _ = (1 + γ) ^ 2 - 1 -
              (Real.log (1 + γ) - ((Nb : ℝ) / L) * Real.log 2) := by
            rw [hpow2, hzpow3, div_self hs_pos.ne', mul_one, mul_one]
          _ > 0 := hgap
      exact pos_of_mul_pos_right hprod (by positivity)
    exact mul_pos hL_pos (div_pos hnum (sq_pos_of_pos hs_pos))
  intro x hx y hy hxy
  dsimp only
  rw [polyanskiyBLER_def, polyanskiyBLER_def]
  exact ProbabilityTheory.strictAnti_gaussianQ (hz_mono hx hy hxy)

/-- High-SNR limit: `polyanskiyBLER γ Nb L → 0` as $\gamma \to +\infty$ for positive
blocklength `L`. -/
theorem tendsto_polyanskiyBLER_atTop {Nb L : ℕ} (hL : 0 < L) :
    Tendsto (fun γ ↦ polyanskiyBLER γ Nb L) atTop (𝓝 0) := by
  have hz : Tendsto
      (fun γ ↦ (shannonCapacity γ - (Nb : ℝ) / L) / Real.sqrt (channelDispersion γ / L))
      atTop atTop := by
    let c : ℝ := ((Nb : ℝ) / L) * Real.log 2
    have hL_pos : 0 < Real.sqrt L := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hL)
    have hadd1 : Tendsto (fun γ : ℝ ↦ 1 + γ) atTop atTop :=
      tendsto_atTop_add_const_left atTop (1 : ℝ) tendsto_id
    have hlog : Tendsto (fun γ : ℝ ↦ Real.sqrt L * (Real.log (1 + γ) - c)) atTop atTop :=
      ((Real.tendsto_log_atTop.comp hadd1).atTop_add tendsto_const_nhds).const_mul_atTop hL_pos
    refine tendsto_atTop_mono' atTop ?_ hlog
    have hev : ∀ᶠ γ : ℝ in atTop, Real.exp c < 1 + γ ∧ 0 < γ :=
      (hadd1.eventually_gt_atTop (Real.exp c)).and (eventually_gt_atTop 0)
    filter_upwards [hev] with γ hγ
    rw [polyanskiyZ_eq hL hγ.2]
    have h1g : 1 < 1 + γ := by linarith [hγ.2]
    have hs_pos : 0 < Real.sqrt (1 - (1 + γ) ^ (-2 : ℤ)) := by
      have hsq : 1 < (1 + γ) ^ (2 : ℕ) := one_lt_pow₀ h1g (by norm_num)
      rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast]
      exact Real.sqrt_pos.mpr (sub_pos.mpr (inv_lt_one_of_one_lt₀ hsq))
    have hs_le : Real.sqrt (1 - (1 + γ) ^ (-2 : ℤ)) ≤ 1 := by
      refine Real.sqrt_le_one.mpr ?_
      have hnn : 0 ≤ (1 + γ) ^ (-2 : ℤ) := by positivity
      linarith
    have hnum_nn : 0 ≤ Real.sqrt L * (Real.log (1 + γ) - c) := by
      have hlc : c ≤ Real.log (1 + γ) := by
        rw [← Real.log_exp c]
        exact Real.log_le_log (Real.exp_pos c) hγ.1.le
      exact mul_nonneg hL_pos.le (sub_nonneg.mpr hlc)
    rw [← mul_div_assoc]
    exact (le_div_iff₀ hs_pos).mpr (by nlinarith)
  exact ProbabilityTheory.tendsto_gaussianQ_atTop.comp hz

/-- Low-SNR limit: `polyanskiyBLER γ Nb L → 1` as $\gamma \to 0^+$ for positive packet size `Nb`
and blocklength `L`. -/
theorem tendsto_polyanskiyBLER_nhdsGT_zero {Nb L : ℕ} (hNb : 0 < Nb) (hL : 0 < L) :
    Tendsto (fun γ ↦ polyanskiyBLER γ Nb L) (𝓝[>] 0) (𝓝 1) := by
  let c : ℝ := ((Nb : ℝ) / L) * Real.log 2
  have hL_pos : 0 < Real.sqrt L := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hL)
  have hc_pos : 0 < c := by
    have hNb_pos : (0 : ℝ) < Nb := Nat.cast_pos.mpr hNb
    have hLp : (0 : ℝ) < L := Nat.cast_pos.mpr hL
    have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    positivity
  have h1_tend : Tendsto (fun γ : ℝ ↦ 1 + γ) (𝓝[>] 0) (𝓝 1) := by
    have hcont : Continuous (fun γ : ℝ ↦ 1 + γ) := by fun_prop
    have ht : Tendsto (fun γ : ℝ ↦ 1 + γ) (𝓝 0) (𝓝 1) := by
      simpa using hcont.tendsto 0
    exact ht.mono_left nhdsWithin_le_nhds
  have hneg_num : Tendsto (fun γ : ℝ ↦ Real.sqrt L * (c - Real.log (1 + γ)))
      (𝓝[>] 0) (𝓝 (Real.sqrt L * c)) := by
    have hlog : Tendsto (fun γ : ℝ ↦ Real.log (1 + γ)) (𝓝[>] 0) (𝓝 (Real.log 1)) :=
      (Real.continuousAt_log one_ne_zero).tendsto.comp h1_tend
    rw [Real.log_one] at hlog
    simpa using ((tendsto_const_nhds (x := c)).sub hlog).const_mul (Real.sqrt L)
  have hw_tend : Tendsto (fun γ : ℝ ↦ 1 - (1 + γ) ^ (-2 : ℤ)) (𝓝[>] 0) (𝓝 0) := by
    have hpow : Tendsto (fun γ : ℝ ↦ (1 + γ) ^ (-2 : ℤ)) (𝓝[>] 0) (𝓝 ((1 : ℝ) ^ (-2 : ℤ))) :=
      (continuousAt_zpow₀ (x := (1 : ℝ)) (m := (-2 : ℤ)) (Or.inl one_ne_zero)).tendsto.comp h1_tend
    rw [one_zpow] at hpow
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hpow
  have hden_tend : Tendsto (fun γ : ℝ ↦ Real.sqrt (1 - (1 + γ) ^ (-2 : ℤ)))
      (𝓝[>] 0) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hsq : Tendsto (fun γ : ℝ ↦ Real.sqrt (1 - (1 + γ) ^ (-2 : ℤ)))
          (𝓝[>] 0) (𝓝 (Real.sqrt 0)) :=
        (Real.continuous_sqrt.tendsto 0).comp hw_tend
      rwa [Real.sqrt_zero] at hsq
    · filter_upwards [self_mem_nhdsWithin] with γ hγ
      rw [Set.mem_Ioi] at hγ
      have hsq : 1 < (1 + γ) ^ (2 : ℕ) := one_lt_pow₀ (by linarith) (by norm_num)
      rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast]
      exact Real.sqrt_pos.mpr (sub_pos.mpr (inv_lt_one_of_one_lt₀ hsq))
  have hinv_tend : Tendsto (fun γ : ℝ ↦ (Real.sqrt (1 - (1 + γ) ^ (-2 : ℤ)))⁻¹)
      (𝓝[>] 0) atTop :=
    tendsto_inv_nhdsGT_zero.comp hden_tend
  have hpos_prod : Tendsto
      (fun γ : ℝ ↦ Real.sqrt L * (c - Real.log (1 + γ)) /
        Real.sqrt (1 - (1 + γ) ^ (-2 : ℤ)))
      (𝓝[>] 0) atTop := by
    have hm : 0 < Real.sqrt L * c / 2 := by positivity
    have hbase : Tendsto (fun γ : ℝ ↦ (Real.sqrt L * c / 2) *
        (Real.sqrt (1 - (1 + γ) ^ (-2 : ℤ)))⁻¹) (𝓝[>] 0) atTop :=
      hinv_tend.const_mul_atTop hm
    refine tendsto_atTop_mono' (𝓝[>] 0) ?_ hbase
    have hlt : Real.sqrt L * c / 2 < Real.sqrt L * c := by
      have hprod_pos : 0 < Real.sqrt L * c := mul_pos hL_pos hc_pos
      linarith
    have hlb : ∀ᶠ γ : ℝ in 𝓝[>] 0,
        Real.sqrt L * c / 2 ≤ Real.sqrt L * (c - Real.log (1 + γ)) :=
      (tendsto_order.1 hneg_num).1 (Real.sqrt L * c / 2) hlt |>.mono fun _ h ↦ h.le
    filter_upwards [hlb, self_mem_nhdsWithin] with γ hγ_num hγ_pos
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right hγ_num (inv_nonneg.mpr (Real.sqrt_nonneg _))
  have hz_bot : Tendsto
      (fun γ ↦ (shannonCapacity γ - (Nb : ℝ) / L) / Real.sqrt (channelDispersion γ / L))
      (𝓝[>] 0) atBot := by
    have hneg : Tendsto
        (fun γ : ℝ ↦ -(Real.sqrt L * (c - Real.log (1 + γ)) /
          Real.sqrt (1 - (1 + γ) ^ (-2 : ℤ))))
        (𝓝[>] 0) atBot :=
      tendsto_neg_atBot_iff.mpr hpos_prod
    refine hneg.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with γ hγ
    rw [Set.mem_Ioi] at hγ
    rw [polyanskiyZ_eq hL hγ]
    ring
  exact ProbabilityTheory.tendsto_gaussianQ_atBot.comp hz_bot

/-- Algebraic expansion `cuTotalBLER εce εcc = εcc + εce - εcc * εce`. -/
theorem cuTotalBLER_eq_add_sub (εce εcc : ℝ) :
    cuTotalBLER εce εcc = εcc + εce - εcc * εce := by
  rw [cuTotalBLER_def]
  ring

/-- Nonnegativity of `cuTotalBLER` when component BLERs lie in $[0, 1]$. -/
theorem cuTotalBLER_nonneg {εce εcc : ℝ} (hce0 : 0 ≤ εce) (hce1 : εce ≤ 1) (hcc0 : 0 ≤ εcc) :
    0 ≤ cuTotalBLER εce εcc := by
  rw [cuTotalBLER_def]
  have : 0 ≤ 1 - εce := sub_nonneg.mpr hce1
  positivity

/-- Upper bound `cuTotalBLER εce εcc ≤ 1` when component BLERs lie in $[0, 1]$. -/
theorem cuTotalBLER_le_one {εce εcc : ℝ} (hce1 : εce ≤ 1) (hcc1 : εcc ≤ 1) :
    cuTotalBLER εce εcc ≤ 1 := by
  rw [cuTotalBLER_def]
  nlinarith

/-- Lower bound $\epsilon_{ce} \le \epsilon_c$ when $\epsilon_{ce} \le 1$ and
$\epsilon_{cc} \ge 0$. -/
theorem le_cuTotalBLER_left {εce εcc : ℝ} (hce1 : εce ≤ 1) (hcc0 : 0 ≤ εcc) :
    εce ≤ cuTotalBLER εce εcc := by
  rw [cuTotalBLER_def]
  nlinarith

/-- Lower bound $\epsilon_{cc} \le \epsilon_c$ when $\epsilon_{ce} \ge 0$ and
$\epsilon_{cc} \le 1$. -/
theorem le_cuTotalBLER_right {εce εcc : ℝ} (hce0 : 0 ≤ εce) (hcc1 : εcc ≤ 1) :
    εcc ≤ cuTotalBLER εce εcc := by
  rw [cuTotalBLER_def]
  nlinarith

/-- Pointwise maximum lower bound $\max(\epsilon_{cc}, \epsilon_{ce}) \le \epsilon_c$ for
component BLERs in $[0, 1]$. -/
theorem max_le_cuTotalBLER {εce εcc : ℝ} (hce0 : 0 ≤ εce) (hce1 : εce ≤ 1) (hcc0 : 0 ≤ εcc)
    (hcc1 : εcc ≤ 1) :
    max εcc εce ≤ cuTotalBLER εce εcc :=
  max_le (le_cuTotalBLER_right hce0 hcc1) (le_cuTotalBLER_left hce1 hcc0)

/-- Pointwise union upper bound $\epsilon_c \le \epsilon_{cc} + \epsilon_{ce}$ for nonnegative
component BLERs. -/
theorem cuTotalBLER_le_add {εce εcc : ℝ} (hce0 : 0 ≤ εce) (hcc0 : 0 ≤ εcc) :
    cuTotalBLER εce εcc ≤ εcc + εce := by
  rw [cuTotalBLER_eq_add_sub]
  nlinarith

end Papers.arxiv_2310_14251

end
