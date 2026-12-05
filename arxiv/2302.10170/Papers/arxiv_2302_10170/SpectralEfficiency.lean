module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Sravan Kumar Ankireddy, S. Ashwin Hebbar,
Yihan Jiang, Hyeji Kim, Pramod Viswanath, "Compressed Error HARQ: Feedback Communication on
Noise-Asymmetric Channels", arXiv:2302.10170 (v1), https://arxiv.org/abs/2302.10170v1.
Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5,
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2302_10170/README.md.
-/

public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Forward-Channel Spectral Efficiency for Constant-Length Feedback Codes

This module formalizes Section V (Equation (5)) of Ankireddy et al., *Compressed Error HARQ:
Feedback Communication on Noise-Asymmetric Channels* (`arXiv:2302.10170v1`), defining
forward-channel spectral efficiency $\mathrm{SE} = \frac{K Q}{\mathbb{E}[N_c]}(1 - \mathrm{BLER})$,
the constant-length code channel-use factorization $\mathbb{E}[N_c] = N \mathbb{E}[D_c]$,
monotonicity with respect to BLER and expected rounds, and the Bluetooth rate-$1/2$
($K = 800, N = 1600$) evaluation comparison.

## Main declarations

* `Papers.arxiv_2302_10170.spectralEfficiency`,
  `Papers.arxiv_2302_10170.constLengthExpectedChannelUses`: spectral efficiency definition
  (Equation (5)) and constant-length channel-use factorization.
* `Papers.arxiv_2302_10170.spectralEfficiency_bpsk_constLength`,
  `Papers.arxiv_2302_10170.spectralEfficiency_bpsk_constLength_two_mul`: BPSK ($Q = 1$) and
  rate-$1/2$ ($N = 2K$) reductions.
* `Papers.arxiv_2302_10170.spectralEfficiency_nonneg`,
  `Papers.arxiv_2302_10170.spectralEfficiency_pos`,
  `Papers.arxiv_2302_10170.spectralEfficiency_le`,
  `Papers.arxiv_2302_10170.spectralEfficiency_strictAntiOn_bler`,
  `Papers.arxiv_2302_10170.spectralEfficiency_lt_of_expectedChannelUses_lt`,
  `Papers.arxiv_2302_10170.spectralEfficiency_constLength_lt_of_expectedRounds_lt`: bounds and
  strict monotonicity in BLER and expected rounds.
* `Papers.arxiv_2302_10170.bluetoothRateHalf_spectralEfficiency_comparison`: non-degenerate
  intended-domain evaluation witness for the rate-$1/2$ ($K = 800, N = 1600$) Bluetooth setup.

## Source correspondence

* Section V (`results.tex`, Spectral Efficiency), Equation (5):
  `Papers.arxiv_2302_10170.spectralEfficiency`,
  `Papers.arxiv_2302_10170.constLengthExpectedChannelUses`,
  `Papers.arxiv_2302_10170.spectralEfficiency_bpsk_constLength`,
  `Papers.arxiv_2302_10170.spectralEfficiency_bpsk_constLength_two_mul`,
  `Papers.arxiv_2302_10170.spectralEfficiency_nonneg`,
  `Papers.arxiv_2302_10170.spectralEfficiency_le`,
  `Papers.arxiv_2302_10170.spectralEfficiency_strictAntiOn_bler`,
  `Papers.arxiv_2302_10170.spectralEfficiency_constLength_lt_of_expectedRounds_lt`,
  `Papers.arxiv_2302_10170.bluetoothRateHalf_spectralEfficiency_comparison`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2302_10170

/-! ### Forward-Channel Spectral Efficiency and Constant-Length Code Latency Identity -/

/-- Forward-channel spectral efficiency (in $\mathrm{bits/s/Hz}$) of a feedback retransmission
scheme (Section V, Equation (5)):
$$\mathrm{SE} \stackrel{\mathrm{def}}{=} \frac{K Q}{\mathbb{E}[N_c]}(1 - \mathrm{BLER}),$$
where $K$ is the message length in bits, $Q$ is the modulation order ($Q = 1$ for BPSK),
$\mathbb{E}[N_c]$ is the expected total channel uses (`expectedChannelUses`), and $\mathrm{BLER}$
is the block error rate (`bler`). -/
noncomputable def spectralEfficiency (K : ℕ) (Q expectedChannelUses bler : ℝ) : ℝ :=
  ((K : ℝ) * Q / expectedChannelUses) * (1 - bler)

/-- Unfolding lemma for `spectralEfficiency` (Equation (5)). -/
theorem spectralEfficiency_def (K : ℕ) (Q expectedChannelUses bler : ℝ) :
    spectralEfficiency K Q expectedChannelUses bler =
      ((K : ℝ) * Q / expectedChannelUses) * (1 - bler) :=
  rfl

@[simp, grind =]
theorem spectralEfficiency_bler_one (K : ℕ) (Q expectedChannelUses : ℝ) :
    spectralEfficiency K Q expectedChannelUses 1 = 0 := by
  simp [spectralEfficiency]

@[simp, grind =]
theorem spectralEfficiency_zero_msg (Q expectedChannelUses bler : ℝ) :
    spectralEfficiency 0 Q expectedChannelUses bler = 0 := by
  simp [spectralEfficiency]

@[simp, grind =]
theorem spectralEfficiency_bler_zero (K : ℕ) (Q expectedChannelUses : ℝ) :
    spectralEfficiency K Q expectedChannelUses 0 = (K : ℝ) * Q / expectedChannelUses := by
  simp [spectralEfficiency]

/-- Expected total channel uses $\mathbb{E}[N_c] = N \mathbb{E}[D_c]$ of a constant-length
retransmission code with codeword length $N$ per round and expected number of rounds
$\mathbb{E}[D_c]$ (Section V). -/
def constLengthExpectedChannelUses (N : ℕ) (expectedRounds : ℝ) : ℝ :=
  (N : ℝ) * expectedRounds

/-- Unfolding lemma for `constLengthExpectedChannelUses`. -/
theorem constLengthExpectedChannelUses_def (N : ℕ) (expectedRounds : ℝ) :
    constLengthExpectedChannelUses N expectedRounds = (N : ℝ) * expectedRounds :=
  rfl

/-- Expected total channel uses for a constant-length code is strictly positive whenever the block
length $N$ and expected number of rounds $\mathbb{E}[D_c]$ are strictly positive. -/
theorem constLengthExpectedChannelUses_pos {N : ℕ} {expectedRounds : ℝ}
    (hN : 0 < N) (hD : 0 < expectedRounds) :
    0 < constLengthExpectedChannelUses N expectedRounds :=
  mul_pos (Nat.cast_pos.mpr hN) hD

/-- For BPSK modulation ($Q = 1$) and a constant-length code
($\mathbb{E}[N_c] = N \mathbb{E}[D_c]$), the spectral efficiency reduces to the single-round code
rate $R = K / N$ divided by the expected number of rounds $\mathbb{E}[D_c]$, scaled by
$(1 - \mathrm{BLER})$ (Section V, Equation (5) and constant-length substitution). -/
theorem spectralEfficiency_bpsk_constLength (K N : ℕ) (expectedRounds bler : ℝ) :
    spectralEfficiency K 1 (constLengthExpectedChannelUses N expectedRounds) bler =
      (((K : ℝ) / (N : ℝ)) / expectedRounds) * (1 - bler) := by
  simp [spectralEfficiency, constLengthExpectedChannelUses, div_div]

/-- For a rate-$1/2$ constant-length code ($N = 2K$ with $K \neq 0$) under BPSK modulation
($Q = 1$), the spectral efficiency simplifies to $\frac{1/2}{\mathbb{E}[D_c]}(1 - \mathrm{BLER})$
(matching the rate-$1/2$ PHY configuration in Section V). -/
theorem spectralEfficiency_bpsk_constLength_two_mul {K : ℕ} (hK : K ≠ 0)
    (expectedRounds bler : ℝ) :
    spectralEfficiency K 1 (constLengthExpectedChannelUses (2 * K) expectedRounds) bler =
      ((1 / 2 : ℝ) / expectedRounds) * (1 - bler) := by
  rw [spectralEfficiency_bpsk_constLength]
  have hK' : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK
  have hrate : (K : ℝ) / ((2 * K : ℕ) : ℝ) = 1 / 2 := by
    push_cast
    rw [mul_comm (2 : ℝ), div_mul_eq_div_div, div_self hK']
  rw [hrate]

/-- Spectral efficiency is nonnegative whenever the modulation order $Q \ge 0$, expected channel
uses $\mathbb{E}[N_c] > 0$, and $\mathrm{BLER} \le 1$. -/
theorem spectralEfficiency_nonneg (K : ℕ) {Q expectedChannelUses bler : ℝ}
    (hQ : 0 ≤ Q) (hN : 0 < expectedChannelUses) (hbler : bler ≤ 1) :
    0 ≤ spectralEfficiency K Q expectedChannelUses bler := by
  unfold spectralEfficiency
  exact mul_nonneg (div_nonneg (mul_nonneg (Nat.cast_nonneg K) hQ) hN.le) (sub_nonneg.mpr hbler)

/-- Spectral efficiency is strictly positive whenever $K > 0$, $Q > 0$,
$\mathbb{E}[N_c] > 0$, and $\mathrm{BLER} < 1$. -/
theorem spectralEfficiency_pos {K : ℕ} {Q expectedChannelUses bler : ℝ}
    (hK : 0 < K) (hQ : 0 < Q) (hN : 0 < expectedChannelUses) (hbler : bler < 1) :
    0 < spectralEfficiency K Q expectedChannelUses bler := by
  unfold spectralEfficiency
  exact mul_pos (div_pos (mul_pos (Nat.cast_pos.mpr hK) hQ) hN) (sub_pos.mpr hbler)

/-- Spectral efficiency is bounded above by the error-free throughput $K Q / \mathbb{E}[N_c]$
whenever $Q \ge 0$, $\mathbb{E}[N_c] > 0$, and $\mathrm{BLER} \ge 0$. -/
theorem spectralEfficiency_le (K : ℕ) {Q expectedChannelUses bler : ℝ}
    (hQ : 0 ≤ Q) (hN : 0 < expectedChannelUses) (hbler : 0 ≤ bler) :
    spectralEfficiency K Q expectedChannelUses bler ≤ (K : ℝ) * Q / expectedChannelUses := by
  unfold spectralEfficiency
  have hrate : 0 ≤ (K : ℝ) * Q / expectedChannelUses :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg K) hQ) hN.le
  exact mul_le_of_le_one_right hrate (sub_le_self 1 hbler)

/-- At fixed expected channel uses, lowering the Block Error Rate strictly increases spectral
efficiency (Section V, low-latency fixed-retransmission comparison). -/
theorem spectralEfficiency_strictAntiOn_bler {K : ℕ} {Q expectedChannelUses : ℝ}
    (hK : 0 < K) (hQ : 0 < Q) (hN : 0 < expectedChannelUses) {bler₁ bler₂ : ℝ}
    (h12 : bler₁ < bler₂) :
    spectralEfficiency K Q expectedChannelUses bler₂ <
      spectralEfficiency K Q expectedChannelUses bler₁ := by
  unfold spectralEfficiency
  have hrate : 0 < (K : ℝ) * Q / expectedChannelUses :=
    div_pos (mul_pos (Nat.cast_pos.mpr hK) hQ) hN
  exact mul_lt_mul_of_pos_left (sub_lt_sub_left h12 1) hrate

/-- At a fixed target BLER $< 1$, fewer expected channel uses strictly increases spectral
efficiency. -/
theorem spectralEfficiency_lt_of_expectedChannelUses_lt {K : ℕ} {Q n₁ n₂ bler : ℝ}
    (hK : 0 < K) (hQ : 0 < Q) (hn₁ : 0 < n₁) (hn : n₁ < n₂) (hbler : bler < 1) :
    spectralEfficiency K Q n₂ bler < spectralEfficiency K Q n₁ bler := by
  unfold spectralEfficiency
  have hKQ : 0 < (K : ℝ) * Q := mul_pos (Nat.cast_pos.mpr hK) hQ
  have hdiv : (K : ℝ) * Q / n₂ < (K : ℝ) * Q / n₁ := div_lt_div_of_pos_left hKQ hn₁ hn
  exact mul_lt_mul_of_pos_right hdiv (sub_pos.mpr hbler)

/-- For a constant-length code with blocklength $N > 0$ at a fixed target $\mathrm{BLER} < 1$,
reducing the average number of rounds $\mathbb{E}[D_c]$ strictly increases spectral efficiency
(formalizing the latency-to-spectral-efficiency trade-off in Section V). -/
theorem spectralEfficiency_constLength_lt_of_expectedRounds_lt {K N : ℕ} {Q d₁ d₂ bler : ℝ}
    (hK : 0 < K) (hN : 0 < N) (hQ : 0 < Q) (hd₁ : 0 < d₁) (hd : d₁ < d₂) (hbler : bler < 1) :
    spectralEfficiency K Q (constLengthExpectedChannelUses N d₂) bler <
      spectralEfficiency K Q (constLengthExpectedChannelUses N d₁) bler := by
  apply spectralEfficiency_lt_of_expectedChannelUses_lt hK hQ
    (constLengthExpectedChannelUses_pos hN hd₁) _ hbler
  exact mul_lt_mul_of_pos_left hd (Nat.cast_pos.mpr hN)

/-- Concrete non-degenerate intended-domain evaluation witness for the Bluetooth rate-$1/2$ setting
($K = 800$ message bits, $N = 1600$ codeword symbols, BPSK $Q = 1$, target
$\mathrm{BLER} = 10^{-5}$; Section V, Figures 5b and 6b): a $33\%$ reduction in average rounds
from $2.7$ to $1.8$ rounds increases the constant-length spectral efficiency by $50\%$ from
$\frac{1}{5.4}(1 - 10^{-5})$ to $\frac{1}{3.6}(1 - 10^{-5})$ bits/s/Hz. -/
theorem bluetoothRateHalf_spectralEfficiency_comparison :
    spectralEfficiency 800 1 (constLengthExpectedChannelUses 1600 (18 / 10)) (1 / 100000) =
      (5 / 18) * (1 - 1 / 100000) ∧
    spectralEfficiency 800 1 (constLengthExpectedChannelUses 1600 (27 / 10)) (1 / 100000) =
      (5 / 27) * (1 - 1 / 100000) ∧
    spectralEfficiency 800 1 (constLengthExpectedChannelUses 1600 (27 / 10)) (1 / 100000) <
      spectralEfficiency 800 1 (constLengthExpectedChannelUses 1600 (18 / 10)) (1 / 100000) := by
  refine ⟨by norm_num [spectralEfficiency, constLengthExpectedChannelUses],
    by norm_num [spectralEfficiency, constLengthExpectedChannelUses], ?_⟩
  exact spectralEfficiency_constLength_lt_of_expectedRounds_lt
    (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end Papers.arxiv_2302_10170

end
