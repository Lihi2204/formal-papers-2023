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
See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Block-Feedback System Model and AWGN Forward Channel

This module formalizes the multi-round block-feedback communication system over an Additive White
Gaussian Noise (AWGN) forward channel with noiseless active feedback (Section II, Equations (1)–(3))
and the $D$-round Block Error Rate (BLER) objective from Ankireddy et al., *Compressed Error HARQ:
Feedback Communication on Noise-Asymmetric Channels* (`arXiv:2302.10170v1`).

## Main declarations

* `Papers.arxiv_2302_10170.bitToReal`, `Papers.arxiv_2302_10170.bitVecToReal`,
  `Papers.arxiv_2302_10170.bitToReal_mem_Icc`, `Papers.arxiv_2302_10170.bitVecToReal_injective`:
  embedding of binary symbols $\mathrm{ZMod}\,2 \cong \{0,1\}$ and binary symbol vectors
  $\{0,1\}^N$ into $\mathbb{R}$ and $\mathbb{R}^N$.
* `Papers.arxiv_2302_10170.bpskMod`, `Papers.arxiv_2302_10170.bpskModVec`,
  `Papers.arxiv_2302_10170.bpskMod_sq`, `Papers.arxiv_2302_10170.bpskModVec_injective`:
  antipodal BPSK modulation $b \mapsto 1 - 2b \in \{\pm 1\}$ and vector extension.
* `Papers.arxiv_2302_10170.awgnChannelOutput`, `Papers.arxiv_2302_10170.hardThresholdBit`,
  `Papers.arxiv_2302_10170.hardThresholdVec`,
  `Papers.arxiv_2302_10170.hardThresholdVec_awgnChannelOutput`,
  `Papers.arxiv_2302_10170.bpskAwgnChannelOutput`, `Papers.arxiv_2302_10170.bpskHardThresholdBit`,
  `Papers.arxiv_2302_10170.bpskHardThresholdVec`,
  `Papers.arxiv_2302_10170.bpskHardThresholdVec_bpskAwgnChannelOutput`,
  `Papers.arxiv_2302_10170.awgnNoiseMeasure`,
  `Papers.arxiv_2302_10170.instIsProbabilityMeasureAwgnNoiseMeasure`:
  forward AWGN channel $\mathbf{y}^{(i)} = \mathbf{x}^{(i)} + \mathbf{n}^{(i)}$ (Equation (2)) under
  both the literal $\{0,1\}$-embedding and BPSK antipodal modulation $\{\pm 1\}$, exact symbol
  recovery under bounded noise ($|n_j| < 1/2$ and $|n_j| < 1$, respectively), and the isotropic
  Gaussian noise law $\mathcal{N}(0, \sigma^2 I_N)$.
* `Papers.arxiv_2302_10170.BlockFeedbackRound`,
  `Papers.arxiv_2302_10170.BlockFeedbackScheme`,
  `Papers.arxiv_2302_10170.blockFeedbackStep`,
  `Papers.arxiv_2302_10170.blockFeedbackEstimate`,
  `Papers.arxiv_2302_10170.blockFeedbackTransmitted`,
  `Papers.arxiv_2302_10170.blockFeedbackReceived`,
  `Papers.arxiv_2302_10170.blockFeedbackEstimate_succ_eq_decoder`,
  `Papers.arxiv_2302_10170.bpskBlockFeedbackStep`,
  `Papers.arxiv_2302_10170.bpskBlockFeedbackEstimate`,
  `Papers.arxiv_2302_10170.bpskBlockFeedbackReceived`:
  $D$-round block-feedback encoder/decoder architecture and recursive trajectory
  $\mathbf{x}^{(i)} = \phi^{(i)}(\mathbf{u}, \hat{\mathbf{u}}^{(i-1)})$ (Equation (1)),
  $\mathbf{y}^{(i)} = \mathbf{x}^{(i)} + \mathbf{n}^{(i)}$ (Equation (2)), and
  $\hat{\mathbf{u}}^{(i)} = \psi^{(i)}(\mathbf{y}^{(i)}, \hat{\mathbf{u}}^{(i-1)})$ (Equation (3))
  under both $\{0,1\}$-embedding and BPSK modulation.
* `Papers.arxiv_2302_10170.BlockFeedbackRound.PreservesCorrectEstimate`,
  `Papers.arxiv_2302_10170.blockFeedbackEstimate_eq_of_le`,
  `Papers.arxiv_2302_10170.residualErrorThresholdRound`,
  `Papers.arxiv_2302_10170.blockFeedbackStep_residualErrorThresholdRound`,
  `Papers.arxiv_2302_10170.bluetoothUncodedScheme`,
  `Papers.arxiv_2302_10170.blockFeedbackEstimate_bluetoothUncodedScheme_last`,
  `Papers.arxiv_2302_10170.bpskResidualErrorThresholdRound`,
  `Papers.arxiv_2302_10170.bpskBluetoothUncodedScheme`,
  `Papers.arxiv_2302_10170.multiRoundAwgnMeasure`, `Papers.arxiv_2302_10170.blockErrorProb`,
  `Papers.arxiv_2302_10170.blockSuccessProb`,
  `Papers.arxiv_2302_10170.blockErrorProb_nonneg`,
  `Papers.arxiv_2302_10170.blockErrorProb_le_one`,
  `Papers.arxiv_2302_10170.blockErrorProb_add_successProb_eq_one`,
  `Papers.arxiv_2302_10170.bpskBlockErrorProb`,
  `Papers.arxiv_2302_10170.bpskBlockErrorProb_add_successProb_eq_one`:
  preservation of error-free decoding across remaining rounds, concrete uncoded residual-error
  threshold feedback rounds and 4-round $K = 800$ Bluetooth scheme instances, and the $D$-round
  Block Error Rate (BLER) objective $\Pr\{\mathbf{u} \neq \hat{\mathbf{u}}^{(D)}\}$.

## Source correspondence

* Section II (`sysmodel.tex`), Equation (1):
  `Papers.arxiv_2302_10170.BlockFeedbackRound.encoder`,
  `Papers.arxiv_2302_10170.blockFeedbackTransmitted`,
  `Papers.arxiv_2302_10170.blockFeedbackTransmitted_def`,
  `Papers.arxiv_2302_10170.blockFeedbackTransmitted_apply`.
* Section II (`sysmodel.tex`), Equation (2):
  `Papers.arxiv_2302_10170.bitToReal`, `Papers.arxiv_2302_10170.bitVecToReal`,
  `Papers.arxiv_2302_10170.bpskMod`, `Papers.arxiv_2302_10170.bpskModVec`,
  `Papers.arxiv_2302_10170.awgnChannelOutput`, `Papers.arxiv_2302_10170.bpskAwgnChannelOutput`,
  `Papers.arxiv_2302_10170.awgnNoiseMeasure`,
  `Papers.arxiv_2302_10170.blockFeedbackReceived`,
  `Papers.arxiv_2302_10170.bpskBlockFeedbackReceived`,
  `Papers.arxiv_2302_10170.hardThresholdVec_awgnChannelOutput`,
  `Papers.arxiv_2302_10170.bpskHardThresholdVec_bpskAwgnChannelOutput`.
* Section II (`sysmodel.tex`), Equation (3) and BLER objective:
  `Papers.arxiv_2302_10170.BlockFeedbackRound.decoder`,
  `Papers.arxiv_2302_10170.blockFeedbackStep`, `Papers.arxiv_2302_10170.blockFeedbackEstimate`,
  `Papers.arxiv_2302_10170.blockFeedbackEstimate_succ_eq_decoder`,
  `Papers.arxiv_2302_10170.blockFeedbackEstimate_eq_of_le`,
  `Papers.arxiv_2302_10170.bpskBlockFeedbackStep`,
  `Papers.arxiv_2302_10170.bpskBlockFeedbackEstimate`,
  `Papers.arxiv_2302_10170.residualErrorThresholdRound`,
  `Papers.arxiv_2302_10170.blockFeedbackStep_residualErrorThresholdRound`,
  `Papers.arxiv_2302_10170.bluetoothUncodedScheme`,
  `Papers.arxiv_2302_10170.blockFeedbackEstimate_bluetoothUncodedScheme_last`,
  `Papers.arxiv_2302_10170.bpskResidualErrorThresholdRound`,
  `Papers.arxiv_2302_10170.bpskBluetoothUncodedScheme`,
  `Papers.arxiv_2302_10170.multiRoundAwgnMeasure`, `Papers.arxiv_2302_10170.blockErrorProb`,
  `Papers.arxiv_2302_10170.blockErrorProb_add_successProb_eq_one`,
  `Papers.arxiv_2302_10170.bpskBlockErrorProb_add_successProb_eq_one`.

## Formalization Notes

* `sysmodel.tex` (line 4) specifies BPSK modulation ($0 \mapsto +1, 1 \mapsto -1$), while lines
  10–14 literally write $\mathbf{x}^{(i)} \in \{0, 1\}^N$ and
  $\mathbf{y}^{(i)} = \mathbf{x}^{(i)} + \mathbf{n}^{(i)}$. Both channel models are formalized:
  `awgnChannelOutput` (literal $\{0, 1\}$-embedding `bitVecToReal x + n`, threshold $1/2$) and
  `bpskAwgnChannelOutput` (antipodal BPSK modulation `bpskModVec x + n`, threshold $0$ with
  noise tolerance $|n_j| < 1$), together with their respective multi-round block-feedback
  trajectories and BLER definitions.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2302_10170

/-! ### Section 1: Binary-to-Real Channel Embedding and Forward AWGN Channel -/

/-- Embedding of a binary symbol $b \in \mathrm{ZMod}\,2 \cong \{0, 1\}$ into $\mathbb{R}$ via its
canonical natural value $b.\mathrm{val} \in \{0, 1\}$. -/
def bitToReal (b : ZMod 2) : ℝ :=
  (b.val : ℝ)

/-- Unfolding lemma for `bitToReal`. -/
theorem bitToReal_def (b : ZMod 2) : bitToReal b = (b.val : ℝ) := by
  rfl

@[simp, grind =]
theorem bitToReal_zero : bitToReal 0 = 0 := by
  simp [bitToReal]

@[simp, grind =]
theorem bitToReal_one : bitToReal 1 = 1 := by
  rw [bitToReal, ZMod.val_one, Nat.cast_one]

private lemma zmodTwo_eq_zero_or_one (b : ZMod 2) : b = 0 ∨ b = 1 := by
  fin_cases b
  · left; rfl
  · right; rfl

/-- Every binary symbol $b \in \mathrm{ZMod}\,2$ maps under `bitToReal` to $0$ or $1$. -/
theorem bitToReal_eq_zero_or_one (b : ZMod 2) : bitToReal b = 0 ∨ bitToReal b = 1 := by
  rcases zmodTwo_eq_zero_or_one b with rfl | rfl
  · left; exact bitToReal_zero
  · right; exact bitToReal_one

/-- `bitToReal b` is nonnegative for every $b \in \mathrm{ZMod}\,2$. -/
theorem bitToReal_nonneg (b : ZMod 2) : 0 ≤ bitToReal b :=
  Nat.cast_nonneg b.val

/-- `bitToReal b` is at most $1$ for every $b \in \mathrm{ZMod}\,2$. -/
theorem bitToReal_le_one (b : ZMod 2) : bitToReal b ≤ 1 := by
  rcases bitToReal_eq_zero_or_one b with h | h <;> linarith

/-- The embedded real value `bitToReal b` lies in the unit interval $[0, 1]$. -/
theorem bitToReal_mem_Icc (b : ZMod 2) : bitToReal b ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨bitToReal_nonneg b, bitToReal_le_one b⟩

/-- The binary-to-real symbol embedding `bitToReal` is injective. -/
theorem bitToReal_injective : Function.Injective bitToReal :=
  Nat.cast_injective.comp (ZMod.val_injective 2)

/-- Coordinatewise embedding of a binary vector $\mathbf{x} \in \{0, 1\}^N$ into $\mathbb{R}^N$. -/
def bitVecToReal {N : ℕ} (x : Fin N → ZMod 2) : Fin N → ℝ :=
  fun j ↦ bitToReal (x j)

/-- Unfolding lemma for `bitVecToReal`. -/
theorem bitVecToReal_def {N : ℕ} (x : Fin N → ZMod 2) :
    bitVecToReal x = fun j ↦ bitToReal (x j) := by
  rfl

@[simp, grind =]
theorem bitVecToReal_apply {N : ℕ} (x : Fin N → ZMod 2) (j : Fin N) :
    bitVecToReal x j = bitToReal (x j) := by
  rfl

@[simp, grind =]
theorem bitVecToReal_zero {N : ℕ} : bitVecToReal (0 : Fin N → ZMod 2) = 0 := by
  ext j
  simp

/-- The coordinatewise binary vector embedding `bitVecToReal` is injective. -/
theorem bitVecToReal_injective {N : ℕ} : Function.Injective (bitVecToReal (N := N)) := by
  intro x₁ x₂ h
  ext j
  exact bitToReal_injective (congr_fun h j)

/-- Antipodal Binary Phase-Shift Keying (BPSK) modulation $b \mapsto 1 - 2b$, mapping
$0 \mapsto +1$ and $1 \mapsto -1$. -/
def bpskMod (b : ZMod 2) : ℝ :=
  1 - 2 * bitToReal b

/-- Unfolding lemma for `bpskMod`. -/
theorem bpskMod_def (b : ZMod 2) : bpskMod b = 1 - 2 * bitToReal b := by
  rfl

@[simp, grind =]
theorem bpskMod_zero : bpskMod 0 = 1 := by
  simp [bpskMod]

@[simp, grind =]
theorem bpskMod_one : bpskMod 1 = -1 := by
  norm_num [bpskMod]

/-- Every BPSK-modulated symbol has unit energy: $(\mathrm{bpskMod}(b))^2 = 1$. -/
@[simp, grind =]
theorem bpskMod_sq (b : ZMod 2) : bpskMod b ^ 2 = 1 := by
  rcases bitToReal_eq_zero_or_one b with h | h <;> rw [bpskMod, h] <;> norm_num

/-- BPSK modulation `bpskMod` is injective. -/
theorem bpskMod_injective : Function.Injective bpskMod := by
  intro a b hab
  apply bitToReal_injective
  linarith [ show 1 - 2 * bitToReal a = 1 - 2 * bitToReal b from hab ]

/-- Coordinatewise BPSK modulation of a binary symbol vector $\mathbf{x} \in \{0, 1\}^N$. -/
def bpskModVec {N : ℕ} (x : Fin N → ZMod 2) : Fin N → ℝ :=
  fun j ↦ bpskMod (x j)

/-- Unfolding lemma for `bpskModVec`. -/
theorem bpskModVec_def {N : ℕ} (x : Fin N → ZMod 2) :
    bpskModVec x = fun j ↦ bpskMod (x j) := by
  rfl

@[simp, grind =]
theorem bpskModVec_apply {N : ℕ} (x : Fin N → ZMod 2) (j : Fin N) :
    bpskModVec x j = bpskMod (x j) := by
  rfl

/-- Coordinatewise BPSK vector modulation `bpskModVec` is injective. -/
theorem bpskModVec_injective {N : ℕ} : Function.Injective (bpskModVec (N := N)) := by
  intro x₁ x₂ h
  ext j
  exact bpskMod_injective (congr_fun h j)

/-- Forward Additive White Gaussian Noise (AWGN) channel output (Section II, Equation (2)):
$\mathbf{y}^{(i)} = \mathbf{x}^{(i)} + \mathbf{n}^{(i)} \in \mathbb{R}^N$ for transmitted binary
vector $\mathbf{x}^{(i)} \in \{0, 1\}^N$ and additive noise vector
$\mathbf{n}^{(i)} \in \mathbb{R}^N$. -/
def awgnChannelOutput {N : ℕ} (x : Fin N → ZMod 2) (n : Fin N → ℝ) : Fin N → ℝ :=
  bitVecToReal x + n

/-- Unfolding lemma for `awgnChannelOutput`. -/
theorem awgnChannelOutput_def {N : ℕ} (x : Fin N → ZMod 2) (n : Fin N → ℝ) :
    awgnChannelOutput x n = bitVecToReal x + n := by
  rfl

@[simp, grind =]
theorem awgnChannelOutput_apply {N : ℕ} (x : Fin N → ZMod 2) (n : Fin N → ℝ) (j : Fin N) :
    awgnChannelOutput x n j = bitToReal (x j) + n j := by
  rfl

@[simp, grind =]
theorem awgnChannelOutput_zero_noise {N : ℕ} (x : Fin N → ZMod 2) :
    awgnChannelOutput x 0 = bitVecToReal x := by
  ext j
  simp

/-- Scalar hard-decision threshold slicer at $1/2$ for $\{0, 1\}$-embedded binary transmissions. -/
noncomputable def hardThresholdBit (y : ℝ) : ZMod 2 :=
  if (1 : ℝ) / 2 ≤ y then 1 else 0

/-- Unfolding lemma for `hardThresholdBit`. -/
theorem hardThresholdBit_def (y : ℝ) :
    hardThresholdBit y = if (1 : ℝ) / 2 ≤ y then 1 else 0 := by
  rfl

/-- Scalar hard-threshold decoding exactly recovers a transmitted bit $b \in \{0, 1\}$ whenever the
additive noise magnitude is strictly below $1/2$. -/
theorem hardThresholdBit_add_noise (b : ZMod 2) {e : ℝ} (he : |e| < 1 / 2) :
    hardThresholdBit (bitToReal b + e) = b := by
  rw [abs_lt] at he
  rcases zmodTwo_eq_zero_or_one b with rfl | rfl
  · rw [bitToReal_zero, zero_add, hardThresholdBit]
    split_ifs with h
    · exfalso; linarith
    · rfl
  · rw [bitToReal_one, hardThresholdBit]
    split_ifs with h
    · rfl
    · exfalso; linarith

@[simp, grind =]
theorem hardThresholdBit_bitToReal (b : ZMod 2) : hardThresholdBit (bitToReal b) = b := by
  simpa using hardThresholdBit_add_noise b (e := 0) (by norm_num)

/-- Coordinatewise hard-decision threshold decoder on $\mathbb{R}^N$ at threshold $1/2$. -/
noncomputable def hardThresholdVec {N : ℕ} (y : Fin N → ℝ) : Fin N → ZMod 2 :=
  fun j ↦ hardThresholdBit (y j)

/-- Unfolding lemma for `hardThresholdVec`. -/
theorem hardThresholdVec_def {N : ℕ} (y : Fin N → ℝ) :
    hardThresholdVec y = fun j ↦ hardThresholdBit (y j) := by
  rfl

@[simp, grind =]
theorem hardThresholdVec_apply {N : ℕ} (y : Fin N → ℝ) (j : Fin N) :
    hardThresholdVec y j = hardThresholdBit (y j) := by
  rfl

@[simp, grind =]
theorem hardThresholdVec_bitVecToReal {N : ℕ} (x : Fin N → ZMod 2) :
    hardThresholdVec (bitVecToReal x) = x := by
  ext j
  simp

/-- Coordinatewise hard-threshold decoding recovers the transmitted binary vector $\mathbf{x}$ from
the AWGN channel output $\mathbf{y} = \mathbf{x} + \mathbf{n}$ whenever $|n_j| < 1/2$ for every
coordinate $j$. -/
theorem hardThresholdVec_awgnChannelOutput {N : ℕ} (x : Fin N → ZMod 2) {n : Fin N → ℝ}
    (hn : ∀ j, |n j| < 1 / 2) :
    hardThresholdVec (awgnChannelOutput x n) = x := by
  ext j
  exact hardThresholdBit_add_noise (x j) (hn j)

/-- Unique identifiability of the transmitted binary vector under noise bounded by $1/2$: if two
transmissions with noise magnitudes strictly below $1/2$ produce the same channel output, the
transmitted binary vectors are equal. -/
theorem awgnChannelOutput_eq_imp_eq_of_abs_lt_half {N : ℕ} {x₁ x₂ : Fin N → ZMod 2}
    {n₁ n₂ : Fin N → ℝ} (hn₁ : ∀ j, |n₁ j| < 1 / 2) (hn₂ : ∀ j, |n₂ j| < 1 / 2)
    (h : awgnChannelOutput x₁ n₁ = awgnChannelOutput x₂ n₂) :
    x₁ = x₂ := by
  rw [← hardThresholdVec_awgnChannelOutput x₁ hn₁, h, hardThresholdVec_awgnChannelOutput x₂ hn₂]

/-- BPSK-modulated forward AWGN channel output (`sysmodel.tex` line 4 & Eq. (2)):
$\mathbf{y}^{(i)} = \mathrm{bpskModVec}(\mathbf{x}^{(i)}) + \mathbf{n}^{(i)} \in \mathbb{R}^N$,
mapping $0 \mapsto +1$ and $1 \mapsto -1$ prior to additive Gaussian noise. -/
def bpskAwgnChannelOutput {N : ℕ} (x : Fin N → ZMod 2) (n : Fin N → ℝ) : Fin N → ℝ :=
  bpskModVec x + n

/-- Unfolding lemma for `bpskAwgnChannelOutput`. -/
theorem bpskAwgnChannelOutput_def {N : ℕ} (x : Fin N → ZMod 2) (n : Fin N → ℝ) :
    bpskAwgnChannelOutput x n = bpskModVec x + n := by
  rfl

@[simp, grind =]
theorem bpskAwgnChannelOutput_apply {N : ℕ} (x : Fin N → ZMod 2) (n : Fin N → ℝ) (j : Fin N) :
    bpskAwgnChannelOutput x n j = bpskMod (x j) + n j := by
  rfl

@[simp, grind =]
theorem bpskAwgnChannelOutput_zero_noise {N : ℕ} (x : Fin N → ZMod 2) :
    bpskAwgnChannelOutput x 0 = bpskModVec x := by
  ext j
  simp

/-- Scalar hard-decision threshold slicer at $0$ for BPSK-modulated symbols
($0 \mapsto +1$, $1 \mapsto -1$). -/
noncomputable def bpskHardThresholdBit (y : ℝ) : ZMod 2 :=
  if y ≤ 0 then 1 else 0

/-- Unfolding lemma for `bpskHardThresholdBit`. -/
theorem bpskHardThresholdBit_def (y : ℝ) :
    bpskHardThresholdBit y = if y ≤ 0 then 1 else 0 := by
  rfl

/-- Scalar BPSK hard-threshold decoding exactly recovers a transmitted bit $b \in \{0, 1\}$
whenever the additive noise magnitude is strictly below $1$. -/
theorem bpskHardThresholdBit_add_noise (b : ZMod 2) {e : ℝ} (he : |e| < 1) :
    bpskHardThresholdBit (bpskMod b + e) = b := by
  rw [abs_lt] at he
  rcases zmodTwo_eq_zero_or_one b with rfl | rfl
  · rw [bpskMod_zero, bpskHardThresholdBit]
    split_ifs with h
    · exfalso; linarith
    · rfl
  · rw [bpskMod_one, bpskHardThresholdBit]
    split_ifs with h
    · rfl
    · exfalso; linarith

@[simp, grind =]
theorem bpskHardThresholdBit_bpskMod (b : ZMod 2) :
    bpskHardThresholdBit (bpskMod b) = b := by
  simpa using bpskHardThresholdBit_add_noise b (e := 0) (by norm_num)

/-- Coordinatewise BPSK hard-decision threshold decoder on $\mathbb{R}^N$ at threshold $0$. -/
noncomputable def bpskHardThresholdVec {N : ℕ} (y : Fin N → ℝ) : Fin N → ZMod 2 :=
  fun j ↦ bpskHardThresholdBit (y j)

/-- Unfolding lemma for `bpskHardThresholdVec`. -/
theorem bpskHardThresholdVec_def {N : ℕ} (y : Fin N → ℝ) :
    bpskHardThresholdVec y = fun j ↦ bpskHardThresholdBit (y j) := by
  rfl

@[simp, grind =]
theorem bpskHardThresholdVec_apply {N : ℕ} (y : Fin N → ℝ) (j : Fin N) :
    bpskHardThresholdVec y j = bpskHardThresholdBit (y j) := by
  rfl

@[simp, grind =]
theorem bpskHardThresholdVec_bpskModVec {N : ℕ} (x : Fin N → ZMod 2) :
    bpskHardThresholdVec (bpskModVec x) = x := by
  ext j
  simp

/-- Coordinatewise BPSK hard-threshold decoding recovers the transmitted binary vector
$\mathbf{x}$ from `bpskAwgnChannelOutput x n` whenever $|n_j| < 1$ for every coordinate $j$. -/
theorem bpskHardThresholdVec_bpskAwgnChannelOutput {N : ℕ} (x : Fin N → ZMod 2)
    {n : Fin N → ℝ} (hn : ∀ j, |n j| < 1) :
    bpskHardThresholdVec (bpskAwgnChannelOutput x n) = x := by
  ext j
  exact bpskHardThresholdBit_add_noise (x j) (hn j)

/-- Unique identifiability of the transmitted BPSK-modulated binary vector under noise bounded by
$1$. -/
theorem bpskAwgnChannelOutput_eq_imp_eq_of_abs_lt_one {N : ℕ} {x₁ x₂ : Fin N → ZMod 2}
    {n₁ n₂ : Fin N → ℝ} (hn₁ : ∀ j, |n₁ j| < 1) (hn₂ : ∀ j, |n₂ j| < 1)
    (h : bpskAwgnChannelOutput x₁ n₁ = bpskAwgnChannelOutput x₂ n₂) :
    x₁ = x₂ := by
  rw [← bpskHardThresholdVec_bpskAwgnChannelOutput x₁ hn₁, h,
    bpskHardThresholdVec_bpskAwgnChannelOutput x₂ hn₂]

/-- Isotropic $N$-dimensional Gaussian noise distribution $\mathcal{N}(0, \sigma^2 I_N)$ on
$\mathbb{R}^N$ (Section II, Equation (2)), constructed as the finite product of independent
one-dimensional $\mathcal{N}(0, \sigma^2)$ measures. -/
noncomputable def awgnNoiseMeasure (N : ℕ) (σ : ℝ≥0) : Measure (Fin N → ℝ) :=
  Measure.pi (fun _ : Fin N ↦ gaussianReal 0 (σ ^ 2))

/-- Unfolding lemma for `awgnNoiseMeasure`. -/
theorem awgnNoiseMeasure_def (N : ℕ) (σ : ℝ≥0) :
    awgnNoiseMeasure N σ = Measure.pi (fun _ : Fin N ↦ gaussianReal 0 (σ ^ 2)) := by
  rfl

/-- The isotropic Gaussian noise law `awgnNoiseMeasure N σ` is a probability measure on
$\mathbb{R}^N$. -/
instance instIsProbabilityMeasureAwgnNoiseMeasure (N : ℕ) (σ : ℝ≥0) :
    IsProbabilityMeasure (awgnNoiseMeasure N σ) := by
  unfold awgnNoiseMeasure
  infer_instance

/-! ### Section 2: Multi-Round Block-Feedback Communication System -/

/-- Encoder-decoder pair $(\phi^{(i)}, \psi^{(i)})$ for a single communication round of a
block-feedback system with message length $K$ and blocklength $N$ (Section II, Equations (1)
and (3)). -/
@[ext]
structure BlockFeedbackRound (K N : ℕ) where
  /-- Round encoder $\phi^{(i)} : \{0,1\}^K \times \{0,1\}^K \to \{0,1\}^N$ mapping the true
  message $\mathbf{u}$ and previous message estimate $\hat{\mathbf{u}}^{(i-1)}$ to the transmitted
  binary block $\mathbf{x}^{(i)}$ (Equation (1)). -/
  encoder : (Fin K → ZMod 2) → (Fin K → ZMod 2) → (Fin N → ZMod 2)
  /-- Round decoder $\psi^{(i)} : \mathbb{R}^N \times \{0,1\}^K \to \{0,1\}^K$ mapping the
  received real vector $\mathbf{y}^{(i)}$ and previous message estimate $\hat{\mathbf{u}}^{(i-1)}$
  to the updated binary message estimate $\hat{\mathbf{u}}^{(i)}$ (Equation (3)). -/
  decoder : (Fin N → ℝ) → (Fin K → ZMod 2) → (Fin K → ZMod 2)

/-- A $D$-round block-feedback communication scheme $\{\phi^{(i)}, \psi^{(i)}\}_{i=1}^D$ with
message length $K$ and blocklength $N$ per round. -/
abbrev BlockFeedbackScheme (K N D : ℕ) : Type :=
  Fin D → BlockFeedbackRound K N

/-- Single-round block-feedback state transition combining encoding (Equation (1)), forward AWGN
channel transmission (Equation (2)), and feedback decoding (Equation (3)):
$\hat{\mathbf{u}}^{(i)} = \psi^{(i)}(\phi^{(i)}(\mathbf{u}, \hat{\mathbf{u}}^{(i-1)}) +
\mathbf{n}^{(i)}, \hat{\mathbf{u}}^{(i-1)})$. -/
def blockFeedbackStep {K N : ℕ} (r : BlockFeedbackRound K N) (u uHatPrev : Fin K → ZMod 2)
    (noise : Fin N → ℝ) : Fin K → ZMod 2 :=
  r.decoder (awgnChannelOutput (r.encoder u uHatPrev) noise) uHatPrev

/-- Unfolding lemma for `blockFeedbackStep`. -/
theorem blockFeedbackStep_def {K N : ℕ} (r : BlockFeedbackRound K N)
    (u uHatPrev : Fin K → ZMod 2) (noise : Fin N → ℝ) :
    blockFeedbackStep r u uHatPrev noise =
      r.decoder (awgnChannelOutput (r.encoder u uHatPrev) noise) uHatPrev := by rfl

@[simp, grind =]
theorem blockFeedbackStep_apply {K N : ℕ} (r : BlockFeedbackRound K N)
    (u uHatPrev : Fin K → ZMod 2) (noise : Fin N → ℝ) (k : Fin K) :
    blockFeedbackStep r u uHatPrev noise k =
      r.decoder (awgnChannelOutput (r.encoder u uHatPrev) noise) uHatPrev k := by rfl

/-- Multi-round message estimate trajectory $\{\hat{\mathbf{u}}^{(i)}\}_{i=0}^D$ across a $D$-round
block-feedback scheme, initialized at $\hat{\mathbf{u}}^{(0)} = \mathtt{uHat0}$ and evolving at each
round $i \in \{0, \dots, D-1\}$ via `blockFeedbackStep`. -/
def blockFeedbackEstimate {K N D : ℕ} (scheme : BlockFeedbackScheme K N D)
    (u uHat0 : Fin K → ZMod 2) (noise : Fin D → Fin N → ℝ) : Fin (D + 1) → (Fin K → ZMod 2) :=
  Fin.induction uHat0 (fun i uHatPrev ↦ blockFeedbackStep (scheme i) u uHatPrev (noise i))

/-- Unfolding lemma for `blockFeedbackEstimate`. -/
theorem blockFeedbackEstimate_def {K N D : ℕ} (scheme : BlockFeedbackScheme K N D)
    (u uHat0 : Fin K → ZMod 2) (noise : Fin D → Fin N → ℝ) :
    blockFeedbackEstimate scheme u uHat0 noise =
      Fin.induction uHat0 (fun i uHatPrev ↦ blockFeedbackStep (scheme i) u uHatPrev (noise i)) := by
  rfl

@[simp, grind =]
theorem blockFeedbackEstimate_zero {K N D : ℕ} (scheme : BlockFeedbackScheme K N D)
    (u uHat0 : Fin K → ZMod 2) (noise : Fin D → Fin N → ℝ) :
    blockFeedbackEstimate scheme u uHat0 noise 0 = uHat0 := by
  exact Fin.induction_zero _ _

@[simp, grind =]
theorem blockFeedbackEstimate_succ {K N D : ℕ} (scheme : BlockFeedbackScheme K N D)
    (u uHat0 : Fin K → ZMod 2) (noise : Fin D → Fin N → ℝ) (i : Fin D) :
    blockFeedbackEstimate scheme u uHat0 noise i.succ =
      blockFeedbackStep (scheme i) u
        (blockFeedbackEstimate scheme u uHat0 noise i.castSucc) (noise i) := by
  exact Fin.induction_succ _ _ i

/-- Transmitted binary vector at round $i$ (Section II, Equation (1)):
$\mathbf{x}^{(i)} = \phi^{(i)}(\mathbf{u}, \hat{\mathbf{u}}^{(i-1)})$. -/
def blockFeedbackTransmitted {K N D : ℕ} (scheme : BlockFeedbackScheme K N D)
    (u uHat0 : Fin K → ZMod 2) (noise : Fin D → Fin N → ℝ) (i : Fin D) : Fin N → ZMod 2 :=
  (scheme i).encoder u (blockFeedbackEstimate scheme u uHat0 noise i.castSucc)

/-- Unfolding lemma for `blockFeedbackTransmitted` (Equation (1)). -/
theorem blockFeedbackTransmitted_def {K N D : ℕ} (scheme : BlockFeedbackScheme K N D)
    (u uHat0 : Fin K → ZMod 2) (noise : Fin D → Fin N → ℝ) (i : Fin D) :
    blockFeedbackTransmitted scheme u uHat0 noise i =
      (scheme i).encoder u (blockFeedbackEstimate scheme u uHat0 noise i.castSucc) := by
  rfl

@[simp, grind =]
theorem blockFeedbackTransmitted_apply {K N D : ℕ} (scheme : BlockFeedbackScheme K N D)
    (u uHat0 : Fin K → ZMod 2) (noise : Fin D → Fin N → ℝ) (i : Fin D) (j : Fin N) :
    blockFeedbackTransmitted scheme u uHat0 noise i j =
      (scheme i).encoder u (blockFeedbackEstimate scheme u uHat0 noise i.castSucc) j := by
  rfl

/-- Received real vector at round $i$ (Section II, Equation (2)):
$\mathbf{y}^{(i)} = \mathbf{x}^{(i)} + \mathbf{n}^{(i)}$. -/
def blockFeedbackReceived {K N D : ℕ} (scheme : BlockFeedbackScheme K N D)
    (u uHat0 : Fin K → ZMod 2) (noise : Fin D → Fin N → ℝ) (i : Fin D) : Fin N → ℝ :=
  awgnChannelOutput (blockFeedbackTransmitted scheme u uHat0 noise i) (noise i)

/-- Unfolding lemma for `blockFeedbackReceived` (Equation (2)). -/
theorem blockFeedbackReceived_def {K N D : ℕ} (scheme : BlockFeedbackScheme K N D)
    (u uHat0 : Fin K → ZMod 2) (noise : Fin D → Fin N → ℝ) (i : Fin D) :
    blockFeedbackReceived scheme u uHat0 noise i =
      awgnChannelOutput (blockFeedbackTransmitted scheme u uHat0 noise i) (noise i) := by
  rfl

@[simp, grind =]
theorem blockFeedbackReceived_apply {K N D : ℕ} (scheme : BlockFeedbackScheme K N D)
    (u uHat0 : Fin K → ZMod 2) (noise : Fin D → Fin N → ℝ) (i : Fin D) (j : Fin N) :
    blockFeedbackReceived scheme u uHat0 noise i j =
      bitToReal (blockFeedbackTransmitted scheme u uHat0 noise i j) + noise i j := by
  rfl

/-- Round-$i$ decoder update identity (Section II, Equation (3)):
$\hat{\mathbf{u}}^{(i+1)} = \psi^{(i)}(\mathbf{y}^{(i)}, \hat{\mathbf{u}}^{(i)})$. -/
theorem blockFeedbackEstimate_succ_eq_decoder {K N D : ℕ} (scheme : BlockFeedbackScheme K N D)
    (u uHat0 : Fin K → ZMod 2) (noise : Fin D → Fin N → ℝ) (i : Fin D) :
    blockFeedbackEstimate scheme u uHat0 noise i.succ =
      (scheme i).decoder (blockFeedbackReceived scheme u uHat0 noise i)
        (blockFeedbackEstimate scheme u uHat0 noise i.castSucc) := by
  exact blockFeedbackEstimate_succ scheme u uHat0 noise i

/-- Predicate stating that a round's decoder preserves an already error-free message estimate
$\hat{\mathbf{u}}^{(i-1)} = \mathbf{u}$ regardless of the channel output $\mathbf{y}^{(i)}$
(modeling termination/freezing once error-free decoding is reached; Section II). -/
def BlockFeedbackRound.PreservesCorrectEstimate {K N : ℕ} (r : BlockFeedbackRound K N)
    (u : Fin K → ZMod 2) : Prop :=
  ∀ y : Fin N → ℝ, r.decoder y u = u

/-- Unfolding lemma for `BlockFeedbackRound.PreservesCorrectEstimate`. -/
theorem BlockFeedbackRound.preservesCorrectEstimate_def {K N : ℕ} (r : BlockFeedbackRound K N)
    (u : Fin K → ZMod 2) :
    r.PreservesCorrectEstimate u = ∀ y : Fin N → ℝ, r.decoder y u = u := by rfl

@[grind =]
theorem BlockFeedbackRound.preservesCorrectEstimate_iff {K N : ℕ} (r : BlockFeedbackRound K N)
    (u : Fin K → ZMod 2) :
    r.PreservesCorrectEstimate u ↔ ∀ y : Fin N → ℝ, r.decoder y u = u := by rfl

/-- If a round's decoder preserves the true message estimate $\mathbf{u}$, then a single feedback
step starting from $\hat{\mathbf{u}}^{(i-1)} = \mathbf{u}$ outputs $\mathbf{u}$. -/
theorem blockFeedbackStep_eq_self_of_preserves {K N : ℕ} {r : BlockFeedbackRound K N}
    {u : Fin K → ZMod 2} (hr : r.PreservesCorrectEstimate u) (noise : Fin N → ℝ) :
    blockFeedbackStep r u u noise = u := by
  exact hr (awgnChannelOutput (r.encoder u u) noise)

/-- Single-step preservation of error-free decoding along the estimate trajectory. -/
theorem blockFeedbackEstimate_succ_eq_of_eq {K N D : ℕ} (scheme : BlockFeedbackScheme K N D)
    (u uHat0 : Fin K → ZMod 2) (noise : Fin D → Fin N → ℝ) (i : Fin D)
    (hcorr : (scheme i).PreservesCorrectEstimate u)
    (hi : blockFeedbackEstimate scheme u uHat0 noise i.castSucc = u) :
    blockFeedbackEstimate scheme u uHat0 noise i.succ = u := by
  rw [blockFeedbackEstimate_succ, hi, blockFeedbackStep_eq_self_of_preserves hcorr]

/-- Once the message estimate becomes error-free ($\hat{\mathbf{u}}^{(i)} = \mathbf{u}$) at round
$i$, every subsequent round $j \ge i$ remains error-free ($\hat{\mathbf{u}}^{(j)} = \mathbf{u}$)
whenever each round's decoder preserves an already-correct estimate. -/
theorem blockFeedbackEstimate_eq_of_le {K N D : ℕ} (scheme : BlockFeedbackScheme K N D)
    (u uHat0 : Fin K → ZMod 2) (noise : Fin D → Fin N → ℝ)
    (hcorr : ∀ r : Fin D, (scheme r).PreservesCorrectEstimate u)
    {i j : Fin (D + 1)} (hij : i ≤ j)
    (hi : blockFeedbackEstimate scheme u uHat0 noise i = u) :
    blockFeedbackEstimate scheme u uHat0 noise j = u := by
  induction j using Fin.induction with
  | zero =>
    have h0 : i = 0 := Fin.le_zero_iff.mp hij
    subst h0
    exact hi
  | succ k ih =>
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact hi
    · have hik : i ≤ k.castSucc := Fin.le_castSucc_iff.mpr hlt
      exact blockFeedbackEstimate_succ_eq_of_eq scheme u uHat0 noise k (hcorr k) (ih hik)

/-- If error-free decoding is achieved at any round $i \in \{0, \dots, D\}$, the terminal estimate
$\hat{\mathbf{u}}^{(D)}$ after $D$ rounds is error-free. -/
theorem blockFeedbackEstimate_last_eq_of_eq {K N D : ℕ} (scheme : BlockFeedbackScheme K N D)
    (u uHat0 : Fin K → ZMod 2) (noise : Fin D → Fin N → ℝ)
    (hcorr : ∀ r : Fin D, (scheme r).PreservesCorrectEstimate u)
    {i : Fin (D + 1)} (hi : blockFeedbackEstimate scheme u uHat0 noise i = u) :
    blockFeedbackEstimate scheme u uHat0 noise (Fin.last D) = u :=
  blockFeedbackEstimate_eq_of_le scheme u uHat0 noise hcorr (Fin.le_last i) hi

/-- Concrete uncoded residual-error block-feedback round on $\{0, 1\}^K$: the encoder transmits the
residual error vector $\mathbf{e}^{(i)} = \mathbf{u} - \hat{\mathbf{u}}^{(i-1)} \in \{0, 1\}^K$, and
the decoder updates the estimate via hard-threshold decoding
$\hat{\mathbf{u}}^{(i)} = \hat{\mathbf{u}}^{(i-1)} +
\mathrm{hardThresholdVec}(\mathbf{y}^{(i)})$. -/
noncomputable def residualErrorThresholdRound (K : ℕ) : BlockFeedbackRound K K where
  encoder u uHatPrev := u - uHatPrev
  decoder y uHatPrev := uHatPrev + hardThresholdVec y

/-- Under bounded channel noise ($|n_j| < 1/2$ for all $j$), a single round of
`residualErrorThresholdRound` recovers the true message $\mathbf{u}$ from any prior estimate
$\hat{\mathbf{u}}^{(i-1)}$. -/
theorem blockFeedbackStep_residualErrorThresholdRound {K : ℕ} (u uHatPrev : Fin K → ZMod 2)
    {noise : Fin K → ℝ} (hnoise : ∀ j, |noise j| < 1 / 2) :
    blockFeedbackStep (residualErrorThresholdRound K) u uHatPrev noise = u := by
  unfold blockFeedbackStep residualErrorThresholdRound
  dsimp only
  rw [hardThresholdVec_awgnChannelOutput (u - uHatPrev) hnoise, add_sub_cancel]

/-- Concrete 4-round (1 initial transmission + 3 retransmissions) uncoded block-feedback scheme for
message length $K = 800$ (matching the uncoded PHY evaluation with $K = 800$ and 3 retransmissions
in Section V, Figure 3a). -/
noncomputable def bluetoothUncodedScheme : BlockFeedbackScheme 800 800 4 :=
  fun _ ↦ residualErrorThresholdRound 800

/-- If the terminal round of `bluetoothUncodedScheme` experiences noise magnitude below $1/2$ in
every coordinate, the final estimate $\hat{\mathbf{u}}^{(4)}$ equals the true message
$\mathbf{u}$. -/
theorem blockFeedbackEstimate_bluetoothUncodedScheme_last (u uHat0 : Fin 800 → ZMod 2)
    {noise : Fin 4 → Fin 800 → ℝ} (hnoise : ∀ j : Fin 800, |noise 3 j| < 1 / 2) :
    blockFeedbackEstimate bluetoothUncodedScheme u uHat0 noise (Fin.last 4) = u := by
  have hlast : (Fin.last 4 : Fin 5) = (3 : Fin 4).succ := rfl
  rw [hlast, blockFeedbackEstimate_succ, bluetoothUncodedScheme,
    blockFeedbackStep_residualErrorThresholdRound _ _ hnoise]

/-- Product AWGN noise distribution across $D$ independent communication rounds, where each round's
noise vector $\mathbf{n}^{(i)} \sim \mathcal{N}(0, \sigma^2 I_N)$ is drawn independently from
`awgnNoiseMeasure N σ`. -/
noncomputable def multiRoundAwgnMeasure (N D : ℕ) (σ : ℝ≥0) : Measure (Fin D → Fin N → ℝ) :=
  Measure.pi (fun _ : Fin D ↦ awgnNoiseMeasure N σ)

/-- Unfolding lemma for `multiRoundAwgnMeasure`. -/
theorem multiRoundAwgnMeasure_def (N D : ℕ) (σ : ℝ≥0) :
    multiRoundAwgnMeasure N D σ = Measure.pi (fun _ : Fin D ↦ awgnNoiseMeasure N σ) := by
  rfl

/-- The $D$-round product AWGN noise distribution is a probability measure. -/
instance instIsProbabilityMeasureMultiRoundAwgnMeasure (N D : ℕ) (σ : ℝ≥0) :
    IsProbabilityMeasure (multiRoundAwgnMeasure N D σ) := by
  unfold multiRoundAwgnMeasure
  infer_instance

/-- Block Error Rate (BLER) after $D$ communication rounds (Section II): the probability
$\Pr\{\mathbf{u} \neq \hat{\mathbf{u}}^{(D)}\}$ under the $D$-round AWGN channel law that the final
estimate $\hat{\mathbf{u}}^{(D)}$ differs from the transmitted message $\mathbf{u}$. -/
noncomputable def blockErrorProb {K N D : ℕ} (scheme : BlockFeedbackScheme K N D)
    (u uHat0 : Fin K → ZMod 2) (σ : ℝ≥0) : ℝ :=
  (multiRoundAwgnMeasure N D σ).real
    {noise | blockFeedbackEstimate scheme u uHat0 noise (Fin.last D) ≠ u}

/-- Unfolding lemma for `blockErrorProb`. -/
theorem blockErrorProb_def {K N D : ℕ} (scheme : BlockFeedbackScheme K N D)
    (u uHat0 : Fin K → ZMod 2) (σ : ℝ≥0) :
    blockErrorProb scheme u uHat0 σ =
      (multiRoundAwgnMeasure N D σ).real
        {noise | blockFeedbackEstimate scheme u uHat0 noise (Fin.last D) ≠ u} := by
  rfl

/-- Probability of successful block decoding $\Pr\{\mathbf{u} = \hat{\mathbf{u}}^{(D)}\}$ after $D$
communication rounds. -/
noncomputable def blockSuccessProb {K N D : ℕ} (scheme : BlockFeedbackScheme K N D)
    (u uHat0 : Fin K → ZMod 2) (σ : ℝ≥0) : ℝ :=
  (multiRoundAwgnMeasure N D σ).real
    {noise | blockFeedbackEstimate scheme u uHat0 noise (Fin.last D) = u}

/-- Unfolding lemma for `blockSuccessProb`. -/
theorem blockSuccessProb_def {K N D : ℕ} (scheme : BlockFeedbackScheme K N D)
    (u uHat0 : Fin K → ZMod 2) (σ : ℝ≥0) :
    blockSuccessProb scheme u uHat0 σ =
      (multiRoundAwgnMeasure N D σ).real
        {noise | blockFeedbackEstimate scheme u uHat0 noise (Fin.last D) = u} := by
  rfl

/-- The $D$-round block error probability is nonnegative. -/
theorem blockErrorProb_nonneg {K N D : ℕ} (scheme : BlockFeedbackScheme K N D)
    (u uHat0 : Fin K → ZMod 2) (σ : ℝ≥0) :
    0 ≤ blockErrorProb scheme u uHat0 σ :=
  measureReal_nonneg

/-- The $D$-round block error probability is at most $1$. -/
theorem blockErrorProb_le_one {K N D : ℕ} (scheme : BlockFeedbackScheme K N D)
    (u uHat0 : Fin K → ZMod 2) (σ : ℝ≥0) :
    blockErrorProb scheme u uHat0 σ ≤ 1 :=
  measureReal_le_one

/-- For any measurable $D$-round decoding event, the block error probability and block success
probability sum to $1$. -/
theorem blockErrorProb_add_successProb_eq_one {K N D : ℕ} (scheme : BlockFeedbackScheme K N D)
    (u uHat0 : Fin K → ZMod 2) (σ : ℝ≥0)
    (hmeas : MeasurableSet
      {noise : Fin D → Fin N → ℝ | blockFeedbackEstimate scheme u uHat0 noise (Fin.last D) = u}) :
    blockErrorProb scheme u uHat0 σ + blockSuccessProb scheme u uHat0 σ = 1 := by
  unfold blockErrorProb blockSuccessProb
  have hcompl :
      {noise : Fin D → Fin N → ℝ | blockFeedbackEstimate scheme u uHat0 noise (Fin.last D) ≠ u} =
        {noise : Fin D → Fin N → ℝ |
          blockFeedbackEstimate scheme u uHat0 noise (Fin.last D) = u}ᶜ :=
    rfl
  rw [hcompl, ← measureReal_union disjoint_compl_left hmeas, Set.compl_union_self]
  simp [Measure.real]

/-! ### Section 3: BPSK-Modulated Block-Feedback Trajectory and BLER -/

/-- Single-round BPSK-modulated block-feedback state transition:
$\hat{\mathbf{u}}^{(i)} = \psi^{(i)}(\mathrm{bpskModVec}(\phi^{(i)}(\mathbf{u},
\hat{\mathbf{u}}^{(i-1)})) + \mathbf{n}^{(i)}, \hat{\mathbf{u}}^{(i-1)})$. -/
def bpskBlockFeedbackStep {K N : ℕ} (r : BlockFeedbackRound K N)
    (u uHatPrev : Fin K → ZMod 2) (noise : Fin N → ℝ) : Fin K → ZMod 2 :=
  r.decoder (bpskAwgnChannelOutput (r.encoder u uHatPrev) noise) uHatPrev

/-- Unfolding lemma for `bpskBlockFeedbackStep`. -/
theorem bpskBlockFeedbackStep_def {K N : ℕ} (r : BlockFeedbackRound K N)
    (u uHatPrev : Fin K → ZMod 2) (noise : Fin N → ℝ) :
    bpskBlockFeedbackStep r u uHatPrev noise =
      r.decoder (bpskAwgnChannelOutput (r.encoder u uHatPrev) noise) uHatPrev := by rfl

/-- Multi-round message estimate trajectory under BPSK modulation across $D$ rounds. -/
def bpskBlockFeedbackEstimate {K N D : ℕ} (scheme : BlockFeedbackScheme K N D)
    (u uHat0 : Fin K → ZMod 2) (noise : Fin D → Fin N → ℝ) : Fin (D + 1) → (Fin K → ZMod 2) :=
  Fin.induction uHat0 (fun i uHatPrev ↦ bpskBlockFeedbackStep (scheme i) u uHatPrev (noise i))

@[simp, grind =]
theorem bpskBlockFeedbackEstimate_zero {K N D : ℕ} (scheme : BlockFeedbackScheme K N D)
    (u uHat0 : Fin K → ZMod 2) (noise : Fin D → Fin N → ℝ) :
    bpskBlockFeedbackEstimate scheme u uHat0 noise 0 = uHat0 := by
  exact Fin.induction_zero _ _

@[simp, grind =]
theorem bpskBlockFeedbackEstimate_succ {K N D : ℕ} (scheme : BlockFeedbackScheme K N D)
    (u uHat0 : Fin K → ZMod 2) (noise : Fin D → Fin N → ℝ) (i : Fin D) :
    bpskBlockFeedbackEstimate scheme u uHat0 noise i.succ =
      bpskBlockFeedbackStep (scheme i) u
        (bpskBlockFeedbackEstimate scheme u uHat0 noise i.castSucc) (noise i) := by
  exact Fin.induction_succ _ _ i

/-- Received real vector at round $i$ under BPSK modulation:
$\mathbf{y}^{(i)} = \mathrm{bpskModVec}(\mathbf{x}^{(i)}) + \mathbf{n}^{(i)}$. -/
def bpskBlockFeedbackReceived {K N D : ℕ} (scheme : BlockFeedbackScheme K N D)
    (u uHat0 : Fin K → ZMod 2) (noise : Fin D → Fin N → ℝ) (i : Fin D) : Fin N → ℝ :=
  bpskAwgnChannelOutput
    ((scheme i).encoder u (bpskBlockFeedbackEstimate scheme u uHat0 noise i.castSucc))
    (noise i)

/-- Single-step preservation of error-free decoding under BPSK modulation. -/
theorem bpskBlockFeedbackStep_eq_self_of_preserves {K N : ℕ} {r : BlockFeedbackRound K N}
    {u : Fin K → ZMod 2} (hr : r.PreservesCorrectEstimate u) (noise : Fin N → ℝ) :
    bpskBlockFeedbackStep r u u noise = u := by
  exact hr (bpskAwgnChannelOutput (r.encoder u u) noise)

/-- Once the BPSK block-feedback estimate becomes error-free at round $i$, every subsequent round
$j \ge i$ remains error-free whenever each round's decoder preserves an already-correct
estimate. -/
theorem bpskBlockFeedbackEstimate_eq_of_le {K N D : ℕ} (scheme : BlockFeedbackScheme K N D)
    (u uHat0 : Fin K → ZMod 2) (noise : Fin D → Fin N → ℝ)
    (hcorr : ∀ r : Fin D, (scheme r).PreservesCorrectEstimate u)
    {i j : Fin (D + 1)} (hij : i ≤ j)
    (hi : bpskBlockFeedbackEstimate scheme u uHat0 noise i = u) :
    bpskBlockFeedbackEstimate scheme u uHat0 noise j = u := by
  induction j using Fin.induction with
  | zero =>
    have h0 : i = 0 := Fin.le_zero_iff.mp hij
    subst h0
    exact hi
  | succ k ih =>
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact hi
    · have hik : i ≤ k.castSucc := Fin.le_castSucc_iff.mpr hlt
      rw [bpskBlockFeedbackEstimate_succ, ih hik]
      exact bpskBlockFeedbackStep_eq_self_of_preserves (hcorr k) (noise k)

/-- Concrete uncoded residual-error block-feedback round with BPSK hard-threshold decoding. -/
noncomputable def bpskResidualErrorThresholdRound (K : ℕ) : BlockFeedbackRound K K where
  encoder u uHatPrev := u - uHatPrev
  decoder y uHatPrev := uHatPrev + bpskHardThresholdVec y

/-- Under BPSK channel noise bounded by $|n_j| < 1$ in every coordinate, one round of
`bpskResidualErrorThresholdRound` recovers $\mathbf{u}$ from any prior estimate. -/
theorem bpskBlockFeedbackStep_residualErrorThresholdRound {K : ℕ} (u uHatPrev : Fin K → ZMod 2)
    {noise : Fin K → ℝ} (hnoise : ∀ j, |noise j| < 1) :
    bpskBlockFeedbackStep (bpskResidualErrorThresholdRound K) u uHatPrev noise = u := by
  unfold bpskBlockFeedbackStep bpskResidualErrorThresholdRound
  dsimp only
  rw [bpskHardThresholdVec_bpskAwgnChannelOutput (u - uHatPrev) hnoise, add_sub_cancel]

/-- Concrete 4-round uncoded BPSK block-feedback scheme for $K = 800$ (Section V, Fig. 3a). -/
noncomputable def bpskBluetoothUncodedScheme : BlockFeedbackScheme 800 800 4 :=
  fun _ ↦ bpskResidualErrorThresholdRound 800

/-- If the terminal round of `bpskBluetoothUncodedScheme` experiences noise magnitude below $1$ in
every coordinate, the final estimate $\hat{\mathbf{u}}^{(4)}$ equals $\mathbf{u}$. -/
theorem bpskBlockFeedbackEstimate_bluetoothUncodedScheme_last (u uHat0 : Fin 800 → ZMod 2)
    {noise : Fin 4 → Fin 800 → ℝ} (hnoise : ∀ j : Fin 800, |noise 3 j| < 1) :
    bpskBlockFeedbackEstimate bpskBluetoothUncodedScheme u uHat0 noise (Fin.last 4) = u := by
  have hlast : (Fin.last 4 : Fin 5) = (3 : Fin 4).succ := rfl
  rw [hlast, bpskBlockFeedbackEstimate_succ, bpskBluetoothUncodedScheme,
    bpskBlockFeedbackStep_residualErrorThresholdRound _ _ hnoise]

/-- $D$-round Block Error Rate (BLER) under BPSK modulation. -/
noncomputable def bpskBlockErrorProb {K N D : ℕ} (scheme : BlockFeedbackScheme K N D)
    (u uHat0 : Fin K → ZMod 2) (σ : ℝ≥0) : ℝ :=
  (multiRoundAwgnMeasure N D σ).real
    {noise | bpskBlockFeedbackEstimate scheme u uHat0 noise (Fin.last D) ≠ u}

/-- $D$-round block success probability under BPSK modulation. -/
noncomputable def bpskBlockSuccessProb {K N D : ℕ} (scheme : BlockFeedbackScheme K N D)
    (u uHat0 : Fin K → ZMod 2) (σ : ℝ≥0) : ℝ :=
  (multiRoundAwgnMeasure N D σ).real
    {noise | bpskBlockFeedbackEstimate scheme u uHat0 noise (Fin.last D) = u}

theorem bpskBlockErrorProb_nonneg {K N D : ℕ} (scheme : BlockFeedbackScheme K N D)
    (u uHat0 : Fin K → ZMod 2) (σ : ℝ≥0) :
    0 ≤ bpskBlockErrorProb scheme u uHat0 σ :=
  measureReal_nonneg

theorem bpskBlockErrorProb_le_one {K N D : ℕ} (scheme : BlockFeedbackScheme K N D)
    (u uHat0 : Fin K → ZMod 2) (σ : ℝ≥0) :
    bpskBlockErrorProb scheme u uHat0 σ ≤ 1 :=
  measureReal_le_one

/-- For any measurable $D$-round BPSK decoding event, BLER and success probability sum to $1$. -/
theorem bpskBlockErrorProb_add_successProb_eq_one {K N D : ℕ} (scheme : BlockFeedbackScheme K N D)
    (u uHat0 : Fin K → ZMod 2) (σ : ℝ≥0)
    (hmeas : MeasurableSet
      {noise : Fin D → Fin N → ℝ |
        bpskBlockFeedbackEstimate scheme u uHat0 noise (Fin.last D) = u}) :
    bpskBlockErrorProb scheme u uHat0 σ + bpskBlockSuccessProb scheme u uHat0 σ = 1 := by
  unfold bpskBlockErrorProb bpskBlockSuccessProb
  have hcompl :
      {noise : Fin D → Fin N → ℝ |
        bpskBlockFeedbackEstimate scheme u uHat0 noise (Fin.last D) ≠ u} =
        {noise : Fin D → Fin N → ℝ |
          bpskBlockFeedbackEstimate scheme u uHat0 noise (Fin.last D) = u}ᶜ :=
    rfl
  rw [hcompl, ← measureReal_union disjoint_compl_left hmeas, Set.compl_union_self]
  simp [Measure.real]

/-- Non-degenerate 2-round witness (`K = N = 4`) inhabiting
`BlockFeedbackRound.PreservesCorrectEstimate` with a non-zero residual-error encoder, exact
recovery from `uHat0 = 0` to `u = fun _ ↦ 1` in round 1 under bounded noise, and unconditional
terminal preservation at round 2 via `blockFeedbackEstimate_eq_of_le` and
`bpskBlockFeedbackEstimate_eq_of_le` even under arbitrary round-2 noise. -/
theorem preservesCorrectEstimate_witness :
    let u : Fin 4 → ZMod 2 := fun _ ↦ 1
    let uHat0 : Fin 4 → ZMod 2 := 0
    let r : BlockFeedbackRound 4 4 :=
      { encoder := fun v vHat ↦ v - vHat
        decoder := fun y vHat ↦ if vHat = u then vHat else vHat + hardThresholdVec y }
    let rBpsk : BlockFeedbackRound 4 4 :=
      { encoder := fun v vHat ↦ v - vHat
        decoder := fun y vHat ↦ if vHat = u then vHat else vHat + bpskHardThresholdVec y }
    let scheme : BlockFeedbackScheme 4 4 2 := fun _ ↦ r
    let schemeBpsk : BlockFeedbackScheme 4 4 2 := fun _ ↦ rBpsk
    u ≠ 0 ∧
      r.encoder u uHat0 ≠ 0 ∧
      r.PreservesCorrectEstimate u ∧
      rBpsk.PreservesCorrectEstimate u ∧
      (∀ noise : Fin 2 → Fin 4 → ℝ, (∀ j, |noise 0 j| < 1 / 2) →
        blockFeedbackEstimate scheme u uHat0 noise 1 = u ∧
        blockFeedbackEstimate scheme u uHat0 noise (Fin.last 2) = u) ∧
      (∀ noise : Fin 2 → Fin 4 → ℝ, (∀ j, |noise 0 j| < 1) →
        bpskBlockFeedbackEstimate schemeBpsk u uHat0 noise 1 = u ∧
        bpskBlockFeedbackEstimate schemeBpsk u uHat0 noise (Fin.last 2) = u) := by
  classical
  intro u uHat0 r rBpsk scheme schemeBpsk
  have hu : u ≠ 0 := by
    intro h
    have h0 : (1 : ZMod 2) = 0 := congrFun h 0
    revert h0; decide
  have hneq : uHat0 ≠ u := fun h ↦ hu h.symm
  have hr : r.PreservesCorrectEstimate u := by
    intro y
    simp [r]
  have hrBpsk : rBpsk.PreservesCorrectEstimate u := by
    intro y
    simp [rBpsk]
  refine ⟨hu, ?_, hr, hrBpsk, ?_, ?_⟩
  · simpa [r, uHat0] using hu
  · intro noise hnoise
    have h1 : blockFeedbackEstimate scheme u uHat0 noise 1 = u := by
      have h1_succ : (1 : Fin 3) = (0 : Fin 2).succ := rfl
      have h0_cast : (0 : Fin 2).castSucc = 0 := rfl
      rw [h1_succ, blockFeedbackEstimate_succ, h0_cast, blockFeedbackEstimate_zero]
      change r.decoder (awgnChannelOutput (r.encoder u uHat0) (noise 0)) uHat0 = u
      dsimp only [r]
      simp [hneq, hardThresholdVec_awgnChannelOutput (u - uHat0) hnoise]
    have h2 : blockFeedbackEstimate scheme u uHat0 noise (Fin.last 2) = u :=
      blockFeedbackEstimate_eq_of_le scheme u uHat0 noise (fun _ ↦ hr)
        (by decide : (1 : Fin 3) ≤ Fin.last 2) h1
    exact ⟨h1, h2⟩
  · intro noise hnoise
    have h1 : bpskBlockFeedbackEstimate schemeBpsk u uHat0 noise 1 = u := by
      have h1_succ : (1 : Fin 3) = (0 : Fin 2).succ := rfl
      have h0_cast : (0 : Fin 2).castSucc = 0 := rfl
      rw [h1_succ, bpskBlockFeedbackEstimate_succ, h0_cast, bpskBlockFeedbackEstimate_zero]
      change rBpsk.decoder (bpskAwgnChannelOutput (rBpsk.encoder u uHat0) (noise 0)) uHat0 = u
      dsimp only [rBpsk]
      simp [hneq, bpskHardThresholdVec_bpskAwgnChannelOutput (u - uHat0) hnoise]
    have h2 : bpskBlockFeedbackEstimate schemeBpsk u uHat0 noise (Fin.last 2) = u :=
      bpskBlockFeedbackEstimate_eq_of_le schemeBpsk u uHat0 noise (fun _ ↦ hrBpsk)
        (by decide : (1 : Fin 3) ≤ Fin.last 2) h1
    exact ⟨h1, h2⟩

end Papers.arxiv_2302_10170

end
