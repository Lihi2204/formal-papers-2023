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

public import Papers.arxiv_2302_10170.SystemModel
public import Mathlib.InformationTheory.Hamming

import TauCeti.InformationTheory.Hamming

/-!
# Compressed Error HARQ (CE-HARQ) Algorithm and Error-Monitored Fallback

This module formalizes Section III (`ce_harq_v2.tex`, Fig. 2) and Appendix B (`Appendix.tex`
line 34, continuous compression $\tau = 1$) of Ankireddy et al., *"Compressed Error HARQ: Feedback
Communication on Noise-Asymmetric Channels"* (`arXiv:2302.10170v1`), together with a bridge
instantiating `BlockFeedbackRound` from `Papers.arxiv_2302_10170.SystemModel`:

1. **Error vector, Hamming sparsity, and HARQ vs. CE sparsity check** (`ce_harq_v2.tex` Section
   III-A, Fig. 2 `\encircle{A}`): bitwise XOR residual error vector
   $\mathbf{e}^{(i)} = \mathbf{u} \oplus \hat{\mathbf{u}}^{(i)}$ (`ceHarqErrorVec`), Hamming
   weight/distance identity (`hammingNorm_ceHarqErrorVec_eq_hammingDist`), normalized Hamming
   sparsity $\tau_i = |\mathbf{e}^{(i)}| / K$ (`ceHarqSparsity`), retransmission mode
   (`CeHarqMode`), threshold selection $|\mathbf{e}^{(i)}| < K \tau^\star$ (`ceHarqSelectMode`),
   and boundary specializations at $\tau = 1$ (Appendix B) and $\tau \le 0$.
2. **Two-phase MAC and PHY channel coding and rate factorization** (`ce_harq_v2.tex` Section III-B,
   Equation (4), Fig. 2 `\encircle{B}`): round-1 input `ceHarqRoundOnePhyInput`, mode-dependent
   PHY encoder input `ceHarqPhyInput` and `ceHarqAdaptivePhyInput`, transmitted codeword
   `ceHarqTransmitCodeword`, MAC rate $H(\mathbf{e}^{(i)}) / K$ (`ceHarqMacRate`), PHY rate
   $K / N$ (`ceHarqPhyRate`), effective rate $H(\mathbf{e}^{(i)}) / N$ (`ceHarqEffectiveRate`),
   and the rate factorization `ceHarqMacRate_mul_ceHarqPhyRate`.
3. **Two-stage decoding and XOR error-correction identities** (`ce_harq_v2.tex` Section III-C,
   Fig. 2 `\encircle{C}`): XOR estimate update
   $\hat{\mathbf{u}}^{(i)} = \hat{\mathbf{u}}^{(i-1)} \oplus \hat{\mathbf{e}}^{(i)}$
   (`ceHarqCorrectEstimate`), two-stage receiver decoder (`ceHarqDecodeRound`), residual error
   evolution $\mathbf{e}^{(i)} = \mathbf{e}^{(i-1)} \oplus \hat{\mathbf{e}}^{(i)}$
   (`ceHarqErrorVec_ceHarqCorrectEstimate`), and single-round exact recovery theorems.
4. **Fallback mechanism through error monitoring and Chase combining** (`ce_harq_v2.tex` Section
   III-D): monitored fallback update (`ceHarqFallbackUpdate`), active error vector and physical
   retransmission codeword (`ceHarqFallbackActiveError`, `ceHarqFallbackTransmitCodeword`,
   `ceHarqFallbackTrajectoryCodeword`), Chase combining of repeated AWGN transmissions
   (`chaseCombineAvg`, `ceHarqFallbackChaseCombine_exact_recovery`), and multi-round fallback
   trajectory (`ceHarqFallbackTrajectory`) proving fallback preservation whenever
   $|\mathbf{e}^{(i+1)}_{\mathrm{cand}}| \ge |\mathbf{e}^{(i)}|$ and monotone non-increase of
   error Hamming weight and sparsity across rounds.
5. **`BlockFeedbackRound` instantiation** (`ceHarqModeRound`, `ceHarqAdaptiveRound`): connecting
   the two-phase MAC/PHY encoder and two-stage decoder to the multi-round block-feedback channel
   architecture of Section II.

## Main declarations

* `Papers.arxiv_2302_10170.ceHarqErrorVec`,
  `Papers.arxiv_2302_10170.hammingNorm_ceHarqErrorVec_eq_hammingDist`,
  `Papers.arxiv_2302_10170.ceHarqSparsity`, `Papers.arxiv_2302_10170.CeHarqMode`,
  `Papers.arxiv_2302_10170.ceHarqSelectMode`,
  `Papers.arxiv_2302_10170.ceHarqSelectMode_one_eq_compressedError`,
  `Papers.arxiv_2302_10170.ceHarqSelectMode_eq_harq_of_nonpos`
* `Papers.arxiv_2302_10170.ceHarqRoundOnePhyInput`, `Papers.arxiv_2302_10170.ceHarqPhyInput`,
  `Papers.arxiv_2302_10170.ceHarqAdaptivePhyInput`,
  `Papers.arxiv_2302_10170.ceHarqTransmitCodeword`, `Papers.arxiv_2302_10170.ceHarqMacRate`,
  `Papers.arxiv_2302_10170.ceHarqPhyRate`, `Papers.arxiv_2302_10170.ceHarqEffectiveRate`,
  `Papers.arxiv_2302_10170.ceHarqMacRate_mul_ceHarqPhyRate`
* `Papers.arxiv_2302_10170.ceHarqCorrectEstimate`, `Papers.arxiv_2302_10170.ceHarqDecodeRound`,
  `Papers.arxiv_2302_10170.ceHarqErrorVec_ceHarqCorrectEstimate`,
  `Papers.arxiv_2302_10170.ceHarqDecodeRound_compressedError_exact_recovery`,
  `Papers.arxiv_2302_10170.ceHarqDecodeRound_transmitCodeword_exact_recovery`
* `Papers.arxiv_2302_10170.ceHarqFallbackUpdate`,
  `Papers.arxiv_2302_10170.ceHarqFallbackActiveError`,
  `Papers.arxiv_2302_10170.ceHarqFallbackTransmitCodeword`,
  `Papers.arxiv_2302_10170.chaseCombineAvg`,
  `Papers.arxiv_2302_10170.ceHarqFallbackChaseCombine_exact_recovery`,
  `Papers.arxiv_2302_10170.ceHarqFallbackTrajectory`,
  `Papers.arxiv_2302_10170.ceHarqFallbackTrajectoryCodeword`,
  `Papers.arxiv_2302_10170.antitone_hammingNorm_ceHarqFallbackTrajectory`,
  `Papers.arxiv_2302_10170.antitone_ceHarqSparsity_ceHarqFallbackTrajectory`
* `Papers.arxiv_2302_10170.ceHarqModeRound`, `Papers.arxiv_2302_10170.ceHarqAdaptiveRound`,
  `Papers.arxiv_2302_10170.blockFeedbackStep_ceHarqAdaptiveRound_exact_recovery`

## Source correspondence

* `ce_harq_v2.tex`, Section III (Fig. 2):
  - Section III-A (lines 62–84): `ceHarqErrorVec`, `hammingNorm_ceHarqErrorVec_eq_hammingDist`,
    `ceHarqSparsity`, `CeHarqMode`, `ceHarqSelectMode`, `ceHarqRoundOnePhyInput`.
  - Section III-B (lines 86–101, Eq. (4)): `ceHarqPhyInput`, `ceHarqAdaptivePhyInput`,
    `ceHarqTransmitCodeword`, `ceHarqMacRate`, `ceHarqPhyRate`, `ceHarqEffectiveRate`,
    `ceHarqMacRate_mul_ceHarqPhyRate`.
  - Section III-C (lines 131–133): `ceHarqCorrectEstimate`, `ceHarqDecodeRound`,
    `ceHarqErrorVec_ceHarqCorrectEstimate`, `ceHarqDecodeRound_compressedError_exact_recovery`,
    `ceHarqDecodeRound_transmitCodeword_exact_recovery`.
  - Section III-D (lines 150–159): `ceHarqFallbackUpdate`,
    `ceHarqFallbackActiveError`, `ceHarqFallbackTransmitCodeword`, `chaseCombineAvg`,
    `ceHarqFallbackChaseCombine_exact_recovery`, `ceHarqFallbackTrajectory`,
    `ceHarqFallbackTrajectoryCodeword`, `antitone_hammingNorm_ceHarqFallbackTrajectory`,
    `antitone_ceHarqSparsity_ceHarqFallbackTrajectory`.
* `Appendix.tex`, Appendix B (line 34, continuous compression $\tau = 1$):
  `ceHarqSelectMode_one_eq_compressedError`.

## Formalization Notes

* In `ce_harq_v2.tex` (lines 73, 77), the sparsity rule compares $|\mathbf{e}^{(i)}| < K\tau^\star$
  (CE) against $|\mathbf{e}^{(i)}| > K\tau^\star$ (HARQ) without assigning the equality case;
  `ceHarqSelectMode` triggers `.compressedError` strictly when $|\mathbf{e}^{(i)}| < K\tau^\star$
  and selects `.harq` otherwise. Similarly, in Section III-D (line 158), fallback is triggered
  whenever the candidate error is not strictly sparser ($|\mathbf{e}_{\mathrm{cand}}| \ge
  |\mathbf{e}_{\mathrm{prev}}|$), retaining the previous estimate and retransmitting the
  previous error codeword for Chase combining.
-/

public section

noncomputable section

namespace Papers.arxiv_2302_10170

/-! ### Section 1: Error Vector, Hamming Sparsity, and HARQ vs. CE Sparsity Check -/

section ErrorVectorAndSparsity

private lemma zmod_two_add_self (x : ZMod 2) : x + x = 0 := by revert x; decide
private lemma zmod_two_sub_eq_add (x y : ZMod 2) : x - y = x + y := by revert x y; decide

private lemma pi_zmod_two_add_self {K : ℕ} (u : Fin K → ZMod 2) : u + u = 0 := by
  ext k; exact zmod_two_add_self (u k)

private lemma pi_zmod_two_sub_eq_add {K : ℕ} (u v : Fin K → ZMod 2) : u - v = u + v := by
  ext k; exact zmod_two_sub_eq_add (u k) (v k)

/-- Bitwise XOR residual error vector $\mathbf{e}^{(i)} = \mathbf{u} \oplus \hat{\mathbf{u}}^{(i)}$
between the transmitted message $\mathbf{u} \in \{0, 1\}^K$ and the receiver's estimated message
$\hat{\mathbf{u}}^{(i)} \in \{0, 1\}^K$. -/
def ceHarqErrorVec {K : ℕ} (u uHat : Fin K → ZMod 2) : Fin K → ZMod 2 := u + uHat

/-- Definitional unfolding of `ceHarqErrorVec`. -/
lemma ceHarqErrorVec_def {K : ℕ} (u uHat : Fin K → ZMod 2) :
    ceHarqErrorVec u uHat = u + uHat := by rfl

@[simp, grind =] lemma ceHarqErrorVec_apply {K : ℕ} (u uHat : Fin K → ZMod 2) (k : Fin K) :
    ceHarqErrorVec u uHat k = u k + uHat k := by rfl

@[simp, grind =] lemma ceHarqErrorVec_self {K : ℕ} (u : Fin K → ZMod 2) :
    ceHarqErrorVec u u = 0 := pi_zmod_two_add_self u

@[simp, grind =] lemma ceHarqErrorVec_zero_right {K : ℕ} (u : Fin K → ZMod 2) :
    ceHarqErrorVec u 0 = u := add_zero u

@[simp, grind =] lemma ceHarqErrorVec_zero_left {K : ℕ} (uHat : Fin K → ZMod 2) :
    ceHarqErrorVec 0 uHat = uHat := zero_add uHat

/-- Symmetry of the bitwise XOR error vector:
$\mathbf{u} \oplus \hat{\mathbf{u}} = \hat{\mathbf{u}} \oplus \mathbf{u}$. -/
theorem ceHarqErrorVec_comm {K : ℕ} (u uHat : Fin K → ZMod 2) :
    ceHarqErrorVec u uHat = ceHarqErrorVec uHat u := add_comm u uHat

/-- The error vector $\mathbf{e}^{(i)} = \mathbf{u} \oplus \hat{\mathbf{u}}^{(i)}$ vanishes if and
only if the message estimate equals the true message. -/
@[simp, grind =] theorem ceHarqErrorVec_eq_zero_iff {K : ℕ} {u uHat : Fin K → ZMod 2} :
    ceHarqErrorVec u uHat = 0 ↔ u = uHat := by
  rw [ceHarqErrorVec_def, ← pi_zmod_two_sub_eq_add, sub_eq_zero]

/-- The Hamming weight $|\mathbf{e}^{(i)}|$ of the error vector equals the Hamming distance between
the true message $\mathbf{u}$ and the receiver's estimate $\hat{\mathbf{u}}^{(i)}$. -/
theorem hammingNorm_ceHarqErrorVec_eq_hammingDist {K : ℕ} (u uHat : Fin K → ZMod 2) :
    hammingNorm (ceHarqErrorVec u uHat) = hammingDist u uHat := by
  rw [TauCeti.hammingDist_eq_hammingNorm_sub, ceHarqErrorVec_def, pi_zmod_two_sub_eq_add]

/-- The Hamming weight of the residual error vector vanishes if and only if
$\mathbf{u} = \hat{\mathbf{u}}$. -/
theorem hammingNorm_ceHarqErrorVec_eq_zero_iff {K : ℕ} {u uHat : Fin K → ZMod 2} :
    hammingNorm (ceHarqErrorVec u uHat) = 0 ↔ u = uHat := by
  rw [hammingNorm_eq_zero, ceHarqErrorVec_eq_zero_iff]

/-- Normalized Hamming sparsity $\tau_i = |\mathbf{e}^{(i)}| / K$ of an error vector
$\mathbf{e}^{(i)} \in \{0, 1\}^K$. -/
def ceHarqSparsity {K : ℕ} (e : Fin K → ZMod 2) : ℝ := (hammingNorm e : ℝ) / (K : ℝ)

/-- Definitional unfolding of `ceHarqSparsity`. -/
lemma ceHarqSparsity_def {K : ℕ} (e : Fin K → ZMod 2) :
    ceHarqSparsity e = (hammingNorm e : ℝ) / (K : ℝ) := by rfl

@[simp, grind =] lemma ceHarqSparsity_zero (K : ℕ) :
    ceHarqSparsity (0 : Fin K → ZMod 2) = 0 := by simp [ceHarqSparsity_def]

/-- The Hamming sparsity $\tau_i = |\mathbf{e}^{(i)}| / K$ is always nonnegative. -/
theorem ceHarqSparsity_nonneg {K : ℕ} (e : Fin K → ZMod 2) : 0 ≤ ceHarqSparsity e := by
  rw [ceHarqSparsity_def]; positivity

/-- The Hamming sparsity $\tau_i = |\mathbf{e}^{(i)}| / K$ is at most $1$. -/
theorem ceHarqSparsity_le_one {K : ℕ} (e : Fin K → ZMod 2) : ceHarqSparsity e ≤ 1 := by
  rw [ceHarqSparsity_def]
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · simp
  · have hle : hammingNorm e ≤ K := by simpa using hammingNorm_le_card_fintype (x := e)
    exact div_le_one_of_le₀ (by exact_mod_cast hle) (by positivity)

/-- For positive block length $0 < K$, the sparsity $\tau_i$ vanishes if and only if the error
vector is zero. -/
theorem ceHarqSparsity_eq_zero_iff {K : ℕ} (hK : 0 < K) {e : Fin K → ZMod 2} :
    ceHarqSparsity e = 0 ↔ e = 0 := by
  have hK_pos : (0 : ℝ) < K := by exact_mod_cast hK
  rw [ceHarqSparsity_def, div_eq_zero_iff, Nat.cast_eq_zero, hammingNorm_eq_zero]
  exact or_iff_left hK_pos.ne'

/-- Multiplying the sparsity $\tau_i = |\mathbf{e}^{(i)}| / K$ by $K \neq 0$ recovers the error
Hamming weight $|\mathbf{e}^{(i)}|$. -/
theorem mul_ceHarqSparsity {K : ℕ} (hK : K ≠ 0) (e : Fin K → ZMod 2) :
    (K : ℝ) * ceHarqSparsity e = (hammingNorm e : ℝ) := by
  have hK_ne : (K : ℝ) ≠ 0 := by exact_mod_cast hK
  rw [ceHarqSparsity_def, mul_div_cancel₀ _ hK_ne]

/-- Retransmission mode selected by the CE-HARQ sparsity check: conventional `.harq` retransmission
or `.compressedError` (CE) retransmission. -/
inductive CeHarqMode : Type
  | harq
  | compressedError
  deriving DecidableEq, Repr

/-- Sparsity check rule selecting `.compressedError` when $|\mathbf{e}^{(i)}| < K \tau^\star$ and
falling back to `.harq` otherwise. -/
def ceHarqSelectMode {K : ℕ} (τStar : ℝ) (e : Fin K → ZMod 2) : CeHarqMode :=
  if (hammingNorm e : ℝ) < (K : ℝ) * τStar then .compressedError else .harq

/-- Definitional unfolding of `ceHarqSelectMode`. -/
lemma ceHarqSelectMode_def {K : ℕ} (τStar : ℝ) (e : Fin K → ZMod 2) :
    ceHarqSelectMode τStar e =
      if (hammingNorm e : ℝ) < (K : ℝ) * τStar then .compressedError else .harq := by rfl

@[simp, grind =] theorem ceHarqSelectMode_eq_compressedError_iff {K : ℕ} {τStar : ℝ}
    {e : Fin K → ZMod 2} :
    ceHarqSelectMode τStar e = .compressedError ↔ (hammingNorm e : ℝ) < (K : ℝ) * τStar := by
  rw [ceHarqSelectMode_def]; split_ifs with h <;> simp [h]

@[simp, grind =] theorem ceHarqSelectMode_eq_harq_iff {K : ℕ} {τStar : ℝ}
    {e : Fin K → ZMod 2} :
    ceHarqSelectMode τStar e = .harq ↔ (K : ℝ) * τStar ≤ (hammingNorm e : ℝ) := by
  rw [ceHarqSelectMode_def]
  split_ifs with h
  · simp [not_le_of_gt h]
  · simp [le_of_not_gt h]

/-- For $0 < K$, the sparsity check selects `.compressedError` if and only if the normalized error
sparsity satisfies $\tau_i = |\mathbf{e}^{(i)}| / K < \tau^\star$. -/
theorem ceHarqSelectMode_eq_compressedError_iff_sparsity_lt {K : ℕ} (hK : 0 < K)
    {τStar : ℝ} {e : Fin K → ZMod 2} :
    ceHarqSelectMode τStar e = .compressedError ↔ ceHarqSparsity e < τStar := by
  have hK_pos : (0 : ℝ) < K := by exact_mod_cast hK
  rw [ceHarqSelectMode_eq_compressedError_iff, ceHarqSparsity_def, div_lt_iff₀ hK_pos, mul_comm]

/-- For $0 < K$, the sparsity check selects `.harq` if and only if $\tau^\star \le \tau_i$. -/
theorem ceHarqSelectMode_eq_harq_iff_le_sparsity {K : ℕ} (hK : 0 < K)
    {τStar : ℝ} {e : Fin K → ZMod 2} :
    ceHarqSelectMode τStar e = .harq ↔ τStar ≤ ceHarqSparsity e := by
  have hK_pos : (0 : ℝ) < K := by exact_mod_cast hK
  rw [ceHarqSelectMode_eq_harq_iff, ceHarqSparsity_def, le_div_iff₀ hK_pos, mul_comm]

/-- Continuous compression baseline $\tau^\star = 1$ (Appendix B, line 34): every error vector
$\mathbf{e}$ with Hamming weight $|\mathbf{e}| < K$ selects `.compressedError`. -/
theorem ceHarqSelectMode_one_eq_compressedError {K : ℕ} {e : Fin K → ZMod 2}
    (he : hammingNorm e < K) : ceHarqSelectMode 1 e = .compressedError := by
  rw [ceHarqSelectMode_eq_compressedError_iff, mul_one]; exact_mod_cast he

/-- Nonpositive threshold baseline $\tau^\star \le 0$: every error vector $\mathbf{e}$ selects
conventional `.harq`. -/
theorem ceHarqSelectMode_eq_harq_of_nonpos {K : ℕ} {τStar : ℝ} (hτ : τStar ≤ 0)
    (e : Fin K → ZMod 2) : ceHarqSelectMode τStar e = .harq := by
  rw [ceHarqSelectMode_eq_harq_iff]
  exact (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg K) hτ).trans
    (Nat.cast_nonneg (hammingNorm e))

end ErrorVectorAndSparsity

/-! ### Section 2: Two-Phase MAC & PHY Channel Coding and Effective Rate -/

section TwoPhaseChannelCoding

/-- In Round 1, CE-HARQ always uses conventional HARQ with PHY encoder input
$\mathbf{b}^{(1)} = \mathbf{u}$. -/
def ceHarqRoundOnePhyInput {K : ℕ} (u : Fin K → ZMod 2) : Fin K → ZMod 2 := u

/-- Definitional unfolding of `ceHarqRoundOnePhyInput`. -/
lemma ceHarqRoundOnePhyInput_def {K : ℕ} (u : Fin K → ZMod 2) :
    ceHarqRoundOnePhyInput u = u := by rfl

@[simp, grind =] lemma ceHarqRoundOnePhyInput_apply {K : ℕ} (u : Fin K → ZMod 2) (k : Fin K) :
    ceHarqRoundOnePhyInput u k = u k := by rfl

/-- Mode-dependent PHY encoder input $\mathbf{b}^{(i)} \in \{0, 1\}^K$: equal to the message
$\mathbf{u}$ in `.harq` mode, and equal to the MAC-encoded compressed error
$\phi_{\mathrm{MAC}}(\phi_{\mathrm{AC}}(\mathbf{e}^{(i)}))$ in `.compressedError` mode. -/
def ceHarqPhyInput {K L : ℕ} (mode : CeHarqMode)
    (φAC : (Fin K → ZMod 2) → (Fin L → ZMod 2))
    (φMAC : (Fin L → ZMod 2) → (Fin K → ZMod 2))
    (u e : Fin K → ZMod 2) : Fin K → ZMod 2 :=
  match mode with
  | .harq => u
  | .compressedError => φMAC (φAC e)

/-- Definitional unfolding of `ceHarqPhyInput`. -/
lemma ceHarqPhyInput_def {K L : ℕ} (mode : CeHarqMode)
    (φAC : (Fin K → ZMod 2) → (Fin L → ZMod 2))
    (φMAC : (Fin L → ZMod 2) → (Fin K → ZMod 2))
    (u e : Fin K → ZMod 2) :
    ceHarqPhyInput mode φAC φMAC u e =
      match mode with
      | .harq => u
      | .compressedError => φMAC (φAC e) := by rfl

@[simp, grind =] lemma ceHarqPhyInput_harq {K L : ℕ}
    (φAC : (Fin K → ZMod 2) → (Fin L → ZMod 2))
    (φMAC : (Fin L → ZMod 2) → (Fin K → ZMod 2))
    (u e : Fin K → ZMod 2) : ceHarqPhyInput .harq φAC φMAC u e = u := by rfl

@[simp, grind =] lemma ceHarqPhyInput_compressedError {K L : ℕ}
    (φAC : (Fin K → ZMod 2) → (Fin L → ZMod 2))
    (φMAC : (Fin L → ZMod 2) → (Fin K → ZMod 2))
    (u e : Fin K → ZMod 2) :
    ceHarqPhyInput .compressedError φAC φMAC u e = φMAC (φAC e) := by rfl

/-- Adaptive PHY encoder input selected via `ceHarqSelectMode τStar (ceHarqErrorVec u uHat)`. -/
def ceHarqAdaptivePhyInput {K L : ℕ} (τStar : ℝ)
    (φAC : (Fin K → ZMod 2) → (Fin L → ZMod 2))
    (φMAC : (Fin L → ZMod 2) → (Fin K → ZMod 2))
    (u uHat : Fin K → ZMod 2) : Fin K → ZMod 2 :=
  ceHarqPhyInput (ceHarqSelectMode τStar (ceHarqErrorVec u uHat)) φAC φMAC u
    (ceHarqErrorVec u uHat)

/-- Definitional unfolding of `ceHarqAdaptivePhyInput`. -/
lemma ceHarqAdaptivePhyInput_def {K L : ℕ} (τStar : ℝ)
    (φAC : (Fin K → ZMod 2) → (Fin L → ZMod 2))
    (φMAC : (Fin L → ZMod 2) → (Fin K → ZMod 2))
    (u uHat : Fin K → ZMod 2) :
    ceHarqAdaptivePhyInput τStar φAC φMAC u uHat =
      ceHarqPhyInput (ceHarqSelectMode τStar (ceHarqErrorVec u uHat)) φAC φMAC u
        (ceHarqErrorVec u uHat) := by rfl

/-- When $|\mathbf{u} \oplus \hat{\mathbf{u}}| < K \tau^\star$, the adaptive PHY input is the
MAC-encoded compressed error $\phi_{\mathrm{MAC}}(\phi_{\mathrm{AC}}(\mathbf{u} \oplus
\hat{\mathbf{u}}))$. -/
theorem ceHarqAdaptivePhyInput_of_lt {K L : ℕ} {τStar : ℝ}
    (φAC : (Fin K → ZMod 2) → (Fin L → ZMod 2))
    (φMAC : (Fin L → ZMod 2) → (Fin K → ZMod 2))
    {u uHat : Fin K → ZMod 2}
    (h : (hammingNorm (ceHarqErrorVec u uHat) : ℝ) < (K : ℝ) * τStar) :
    ceHarqAdaptivePhyInput τStar φAC φMAC u uHat =
      φMAC (φAC (ceHarqErrorVec u uHat)) := by
  rw [ceHarqAdaptivePhyInput_def, ceHarqSelectMode_eq_compressedError_iff.mpr h,
    ceHarqPhyInput_compressedError]

/-- When $K \tau^\star \le |\mathbf{u} \oplus \hat{\mathbf{u}}|$, the adaptive PHY input is the
original message $\mathbf{u}$. -/
theorem ceHarqAdaptivePhyInput_of_le {K L : ℕ} {τStar : ℝ}
    (φAC : (Fin K → ZMod 2) → (Fin L → ZMod 2))
    (φMAC : (Fin L → ZMod 2) → (Fin K → ZMod 2))
    {u uHat : Fin K → ZMod 2}
    (h : (K : ℝ) * τStar ≤ (hammingNorm (ceHarqErrorVec u uHat) : ℝ)) :
    ceHarqAdaptivePhyInput τStar φAC φMAC u uHat = u := by
  rw [ceHarqAdaptivePhyInput_def, ceHarqSelectMode_eq_harq_iff.mpr h, ceHarqPhyInput_harq]

/-- Two-phase MAC and PHY transmitted codeword
$\mathbf{x}^{(i)} = \phi_{\mathrm{PHY}}(\mathbf{b}^{(i)}) \in \{0, 1\}^N$ (Equation (4)). -/
def ceHarqTransmitCodeword {K L N : ℕ} (mode : CeHarqMode)
    (φAC : (Fin K → ZMod 2) → (Fin L → ZMod 2))
    (φMAC : (Fin L → ZMod 2) → (Fin K → ZMod 2))
    (φPHY : (Fin K → ZMod 2) → (Fin N → ZMod 2))
    (u e : Fin K → ZMod 2) : Fin N → ZMod 2 :=
  φPHY (ceHarqPhyInput mode φAC φMAC u e)

/-- Definitional unfolding of `ceHarqTransmitCodeword`. -/
lemma ceHarqTransmitCodeword_def {K L N : ℕ} (mode : CeHarqMode)
    (φAC : (Fin K → ZMod 2) → (Fin L → ZMod 2))
    (φMAC : (Fin L → ZMod 2) → (Fin K → ZMod 2))
    (φPHY : (Fin K → ZMod 2) → (Fin N → ZMod 2))
    (u e : Fin K → ZMod 2) :
    ceHarqTransmitCodeword mode φAC φMAC φPHY u e =
      φPHY (ceHarqPhyInput mode φAC φMAC u e) := by rfl

@[simp, grind =] lemma ceHarqTransmitCodeword_harq {K L N : ℕ}
    (φAC : (Fin K → ZMod 2) → (Fin L → ZMod 2))
    (φMAC : (Fin L → ZMod 2) → (Fin K → ZMod 2))
    (φPHY : (Fin K → ZMod 2) → (Fin N → ZMod 2))
    (u e : Fin K → ZMod 2) :
    ceHarqTransmitCodeword .harq φAC φMAC φPHY u e = φPHY u := by rfl

@[simp, grind =] lemma ceHarqTransmitCodeword_compressedError {K L N : ℕ}
    (φAC : (Fin K → ZMod 2) → (Fin L → ZMod 2))
    (φMAC : (Fin L → ZMod 2) → (Fin K → ZMod 2))
    (φPHY : (Fin K → ZMod 2) → (Fin N → ZMod 2))
    (u e : Fin K → ZMod 2) :
    ceHarqTransmitCodeword .compressedError φAC φMAC φPHY u e = φPHY (φMAC (φAC e)) := by rfl

/-- Variable MAC coding rate $R_{\mathrm{MAC}} = H(\mathbf{e}^{(i)}) / K$ mapping compressed error
of length $H(\mathbf{e}^{(i)})$ to $K$ bits. -/
def ceHarqMacRate (H : ℝ) (K : ℕ) : ℝ := H / (K : ℝ)

/-- Definitional unfolding of `ceHarqMacRate`. -/
lemma ceHarqMacRate_def (H : ℝ) (K : ℕ) : ceHarqMacRate H K = H / (K : ℝ) := by rfl

/-- Fixed PHY coding rate $R_{\mathrm{PHY}} = K / N$ mapping $K$ bits to $N$ channel bits. -/
def ceHarqPhyRate (K N : ℕ) : ℝ := (K : ℝ) / (N : ℝ)

/-- Definitional unfolding of `ceHarqPhyRate`. -/
lemma ceHarqPhyRate_def (K N : ℕ) : ceHarqPhyRate K N = (K : ℝ) / (N : ℝ) := by rfl

/-- The PHY coding rate $K / N$ is nonnegative. -/
theorem ceHarqPhyRate_nonneg (K N : ℕ) : 0 ≤ ceHarqPhyRate K N := by
  rw [ceHarqPhyRate_def]; positivity

/-- For $0 < K$ and $0 < N$, the PHY coding rate $K / N$ is strictly positive. -/
theorem ceHarqPhyRate_pos {K N : ℕ} (hK : 0 < K) (hN : 0 < N) : 0 < ceHarqPhyRate K N := by
  rw [ceHarqPhyRate_def]; exact div_pos (by exact_mod_cast hK) (by exact_mod_cast hN)

/-- Effective two-phase coding rate $R_{\mathrm{eff}} = H(\mathbf{e}^{(i)}) / N$. -/
def ceHarqEffectiveRate (H : ℝ) (N : ℕ) : ℝ := H / (N : ℝ)

/-- Definitional unfolding of `ceHarqEffectiveRate`. -/
lemma ceHarqEffectiveRate_def (H : ℝ) (N : ℕ) : ceHarqEffectiveRate H N = H / (N : ℝ) := by rfl

/-- **Two-phase MAC and PHY rate factorization**: for $K \neq 0$, the product of the MAC rate
$H(\mathbf{e}^{(i)}) / K$ and the fixed PHY rate $K / N$ equals the effective rate
$H(\mathbf{e}^{(i)}) / N$. -/
theorem ceHarqMacRate_mul_ceHarqPhyRate {K N : ℕ} (hK : K ≠ 0) (H : ℝ) :
    ceHarqMacRate H K * ceHarqPhyRate K N = ceHarqEffectiveRate H N := by
  have hK_ne : (K : ℝ) ≠ 0 := by exact_mod_cast hK
  rw [ceHarqMacRate_def, ceHarqPhyRate_def, ceHarqEffectiveRate_def, div_mul_div_cancel₀ hK_ne]

@[simp, grind =] theorem ceHarqMacRate_self {K : ℕ} (hK : K ≠ 0) :
    ceHarqMacRate (K : ℝ) K = 1 := by
  have hK_ne : (K : ℝ) ≠ 0 := by exact_mod_cast hK
  rw [ceHarqMacRate_def, div_self hK_ne]

@[simp, grind =] theorem ceHarqEffectiveRate_full (K N : ℕ) :
    ceHarqEffectiveRate (K : ℝ) N = ceHarqPhyRate K N := by rfl

end TwoPhaseChannelCoding

/-! ### Section 3: Two-Stage Decoding & XOR Error Correction Laws -/

section TwoStageDecoding

/-- Receiver XOR error-correction step updating the previous message estimate
$\hat{\mathbf{u}}^{(i-1)}$ with the reconstructed error vector $\hat{\mathbf{e}}^{(i)}$ via
$\hat{\mathbf{u}}^{(i)} = \hat{\mathbf{u}}^{(i-1)} \oplus \hat{\mathbf{e}}^{(i)}$. -/
def ceHarqCorrectEstimate {K : ℕ} (uHatPrev eHat : Fin K → ZMod 2) : Fin K → ZMod 2 :=
  uHatPrev + eHat

/-- Definitional unfolding of `ceHarqCorrectEstimate`. -/
lemma ceHarqCorrectEstimate_def {K : ℕ} (uHatPrev eHat : Fin K → ZMod 2) :
    ceHarqCorrectEstimate uHatPrev eHat = uHatPrev + eHat := by rfl

@[simp, grind =] lemma ceHarqCorrectEstimate_apply {K : ℕ} (uHatPrev eHat : Fin K → ZMod 2)
    (k : Fin K) : ceHarqCorrectEstimate uHatPrev eHat k = uHatPrev k + eHat k := by rfl

@[simp, grind =] lemma ceHarqCorrectEstimate_zero_right {K : ℕ} (uHatPrev : Fin K → ZMod 2) :
    ceHarqCorrectEstimate uHatPrev 0 = uHatPrev := add_zero uHatPrev

@[simp, grind =] lemma ceHarqCorrectEstimate_zero_left {K : ℕ} (eHat : Fin K → ZMod 2) :
    ceHarqCorrectEstimate 0 eHat = eHat := zero_add eHat

/-- Two-stage CE-HARQ receiver decoding: in `.harq` mode outputs the PHY-decoded estimate
$\hat{\mathbf{b}}^{(i)}$ directly; in `.compressedError` mode decodes
$\hat{\mathbf{e}}^{(i)} = \psi_{\mathrm{AC}}(\psi_{\mathrm{MAC}}(\hat{\mathbf{b}}^{(i)}))$ and
updates $\hat{\mathbf{u}}^{(i)} = \hat{\mathbf{u}}^{(i-1)} \oplus \hat{\mathbf{e}}^{(i)}$. -/
def ceHarqDecodeRound {K L : ℕ} (mode : CeHarqMode)
    (ψMAC : (Fin K → ZMod 2) → (Fin L → ZMod 2))
    (ψAC : (Fin L → ZMod 2) → (Fin K → ZMod 2))
    (uHatPrev bHat : Fin K → ZMod 2) : Fin K → ZMod 2 :=
  match mode with
  | .harq => bHat
  | .compressedError => ceHarqCorrectEstimate uHatPrev (ψAC (ψMAC bHat))

/-- Definitional unfolding of `ceHarqDecodeRound`. -/
lemma ceHarqDecodeRound_def {K L : ℕ} (mode : CeHarqMode)
    (ψMAC : (Fin K → ZMod 2) → (Fin L → ZMod 2))
    (ψAC : (Fin L → ZMod 2) → (Fin K → ZMod 2))
    (uHatPrev bHat : Fin K → ZMod 2) :
    ceHarqDecodeRound mode ψMAC ψAC uHatPrev bHat =
      match mode with
      | .harq => bHat
      | .compressedError => ceHarqCorrectEstimate uHatPrev (ψAC (ψMAC bHat)) := by rfl

@[simp, grind =] lemma ceHarqDecodeRound_harq {K L : ℕ}
    (ψMAC : (Fin K → ZMod 2) → (Fin L → ZMod 2))
    (ψAC : (Fin L → ZMod 2) → (Fin K → ZMod 2))
    (uHatPrev bHat : Fin K → ZMod 2) :
    ceHarqDecodeRound .harq ψMAC ψAC uHatPrev bHat = bHat := by rfl

@[simp, grind =] lemma ceHarqDecodeRound_compressedError {K L : ℕ}
    (ψMAC : (Fin K → ZMod 2) → (Fin L → ZMod 2))
    (ψAC : (Fin L → ZMod 2) → (Fin K → ZMod 2))
    (uHatPrev bHat : Fin K → ZMod 2) :
    ceHarqDecodeRound .compressedError ψMAC ψAC uHatPrev bHat =
      ceHarqCorrectEstimate uHatPrev (ψAC (ψMAC bHat)) := by rfl

/-- **Residual error evolution law**: after updating
$\hat{\mathbf{u}}^{(i)} = \hat{\mathbf{u}}^{(i-1)} \oplus \hat{\mathbf{e}}^{(i)}$, the new residual
error vector $\mathbf{e}^{(i)} = \mathbf{u} \oplus \hat{\mathbf{u}}^{(i)}$ equals the XOR
difference $\mathbf{e}^{(i-1)} \oplus \hat{\mathbf{e}}^{(i)}$ between the previous error vector and
its estimate. -/
theorem ceHarqErrorVec_ceHarqCorrectEstimate {K : ℕ}
    (u uHatPrev eHat : Fin K → ZMod 2) :
    ceHarqErrorVec u (ceHarqCorrectEstimate uHatPrev eHat) =
      ceHarqErrorVec (ceHarqErrorVec u uHatPrev) eHat := by
  simp only [ceHarqErrorVec_def, ceHarqCorrectEstimate_def, add_assoc]

/-- The Hamming weight of the updated residual error vector equals the Hamming distance between
the previous error vector $\mathbf{e}^{(i-1)} = \mathbf{u} \oplus \hat{\mathbf{u}}^{(i-1)}$ and
the decoded error estimate $\hat{\mathbf{e}}^{(i)}$. -/
theorem hammingNorm_ceHarqErrorVec_ceHarqCorrectEstimate {K : ℕ}
    (u uHatPrev eHat : Fin K → ZMod 2) :
    hammingNorm (ceHarqErrorVec u (ceHarqCorrectEstimate uHatPrev eHat)) =
      hammingDist (ceHarqErrorVec u uHatPrev) eHat := by
  rw [ceHarqErrorVec_ceHarqCorrectEstimate, hammingNorm_ceHarqErrorVec_eq_hammingDist]

/-- Correcting $\hat{\mathbf{u}}^{(i-1)}$ by the true error vector
$\mathbf{e}^{(i-1)} = \mathbf{u} \oplus \hat{\mathbf{u}}^{(i-1)}$ recovers the message $\mathbf{u}$
exactly. -/
@[simp, grind =] theorem ceHarqCorrectEstimate_ceHarqErrorVec {K : ℕ}
    (u uHatPrev : Fin K → ZMod 2) :
    ceHarqCorrectEstimate uHatPrev (ceHarqErrorVec u uHatPrev) = u := by
  rw [ceHarqCorrectEstimate_def, ceHarqErrorVec_def, add_comm u uHatPrev, ← add_assoc,
    pi_zmod_two_add_self, zero_add]

/-- Exact recovery characterization: the updated estimate
$\hat{\mathbf{u}}^{(i-1)} \oplus \hat{\mathbf{e}}^{(i)}$ equals $\mathbf{u}$ if and only if the
reconstructed error $\hat{\mathbf{e}}^{(i)}$ equals the previous error vector
$\mathbf{u} \oplus \hat{\mathbf{u}}^{(i-1)}$. -/
theorem ceHarqCorrectEstimate_eq_iff {K : ℕ} (u uHatPrev eHat : Fin K → ZMod 2) :
    ceHarqCorrectEstimate uHatPrev eHat = u ↔ eHat = ceHarqErrorVec u uHatPrev := by
  rw [eq_comm, ← ceHarqErrorVec_eq_zero_iff (u := u) (uHat := ceHarqCorrectEstimate uHatPrev eHat),
    ceHarqErrorVec_ceHarqCorrectEstimate, ceHarqErrorVec_eq_zero_iff, eq_comm]

/-- **End-to-end 1-round CE exact recovery theorem**: if MAC decoding recovers the compressed error
$\hat{\mathbf{c}}^{(i)} = \phi_{\mathrm{AC}}(\mathbf{e}^{(i-1)})$ and the entropy code
$(\phi_{\mathrm{AC}}, \psi_{\mathrm{AC}})$ is lossless on the error vector
$\mathbf{e}^{(i-1)} = \mathbf{u} \oplus \hat{\mathbf{u}}^{(i-1)}$, then two-stage CE decoding
recovers $\hat{\mathbf{u}}^{(i)} = \mathbf{u}$ with zero residual error. -/
theorem ceHarqDecodeRound_compressedError_exact_recovery {K L : ℕ}
    (φAC : (Fin K → ZMod 2) → (Fin L → ZMod 2))
    (ψMAC : (Fin K → ZMod 2) → (Fin L → ZMod 2))
    (ψAC : (Fin L → ZMod 2) → (Fin K → ZMod 2))
    (u uHatPrev bHat : Fin K → ZMod 2)
    (hMAC : ψMAC bHat = φAC (ceHarqErrorVec u uHatPrev))
    (hAC : ψAC (φAC (ceHarqErrorVec u uHatPrev)) = ceHarqErrorVec u uHatPrev) :
    ceHarqDecodeRound .compressedError ψMAC ψAC uHatPrev bHat = u ∧
      ceHarqErrorVec u (ceHarqDecodeRound .compressedError ψMAC ψAC uHatPrev bHat) = 0 := by
  have hdec : ceHarqDecodeRound .compressedError ψMAC ψAC uHatPrev bHat = u := by
    rw [ceHarqDecodeRound_compressedError, hMAC, hAC, ceHarqCorrectEstimate_ceHarqErrorVec]
  exact ⟨hdec, by rw [hdec, ceHarqErrorVec_self]⟩

/-- Full transmitter-to-receiver single-round CE exact recovery: when the PHY, MAC, and entropy
decoders invert their corresponding encoders on the error vector
$\mathbf{e}^{(i-1)} = \mathbf{u} \oplus \hat{\mathbf{u}}^{(i-1)}$, `ceHarqDecodeRound` recovers the
transmitted message $\mathbf{u}$ from the received vector $\mathbf{y}^{(i)}$. -/
theorem ceHarqDecodeRound_transmitCodeword_exact_recovery {K L N : ℕ}
    (φAC : (Fin K → ZMod 2) → (Fin L → ZMod 2))
    (φMAC : (Fin L → ZMod 2) → (Fin K → ZMod 2))
    (φPHY : (Fin K → ZMod 2) → (Fin N → ZMod 2))
    (ψPHY : (Fin N → ℝ) → (Fin K → ZMod 2))
    (ψMAC : (Fin K → ZMod 2) → (Fin L → ZMod 2))
    (ψAC : (Fin L → ZMod 2) → (Fin K → ZMod 2))
    (u uHatPrev : Fin K → ZMod 2)
    (y : Fin N → ℝ)
    (hPHY : ψPHY y =
      ceHarqPhyInput .compressedError φAC φMAC u (ceHarqErrorVec u uHatPrev))
    (hMAC : ψMAC (φMAC (φAC (ceHarqErrorVec u uHatPrev))) = φAC (ceHarqErrorVec u uHatPrev))
    (hAC : ψAC (φAC (ceHarqErrorVec u uHatPrev)) = ceHarqErrorVec u uHatPrev) :
    ceHarqDecodeRound .compressedError ψMAC ψAC uHatPrev (ψPHY y) = u ∧
      ceHarqTransmitCodeword .compressedError φAC φMAC φPHY u (ceHarqErrorVec u uHatPrev) =
        φPHY (ψPHY y) := by
  have hrec := ceHarqDecodeRound_compressedError_exact_recovery φAC ψMAC ψAC u uHatPrev (ψPHY y)
    (by rw [hPHY, ceHarqPhyInput_compressedError, hMAC]) hAC
  exact ⟨hrec.1, by rw [hPHY, ceHarqTransmitCodeword_def]⟩

end TwoStageDecoding

/-! ### Section 4: Fallback Mechanism Through Error Monitoring -/

section FallbackMechanism

/-- Error-monitored fallback update (`ce_harq_v2.tex` Section III-D, lines 156–159): accepts the
candidate updated estimate $\hat{\mathbf{u}}_{\mathrm{cand}}$ when its residual error vector is
strictly sparser than the previous error vector
($|\mathbf{u} \oplus \hat{\mathbf{u}}_{\mathrm{cand}}| <
|\mathbf{u} \oplus \hat{\mathbf{u}}_{\mathrm{prev}}|$), and falls back to
$\hat{\mathbf{u}}_{\mathrm{prev}}$ otherwise. -/
def ceHarqFallbackUpdate {K : ℕ} (u uHatPrev uHatCand : Fin K → ZMod 2) : Fin K → ZMod 2 :=
  if hammingNorm (ceHarqErrorVec u uHatCand) < hammingNorm (ceHarqErrorVec u uHatPrev) then
    uHatCand
  else
    uHatPrev

/-- Definitional unfolding of `ceHarqFallbackUpdate`. -/
lemma ceHarqFallbackUpdate_def {K : ℕ} (u uHatPrev uHatCand : Fin K → ZMod 2) :
    ceHarqFallbackUpdate u uHatPrev uHatCand =
      if hammingNorm (ceHarqErrorVec u uHatCand) < hammingNorm (ceHarqErrorVec u uHatPrev) then
        uHatCand
      else
        uHatPrev := by rfl

/-- When the candidate estimate strictly reduces the number of bit errors
($|\mathbf{e}^{(i+1)}_{\mathrm{cand}}| < |\mathbf{e}^{(i)}|$), `ceHarqFallbackUpdate` accepts the
candidate estimate. -/
theorem ceHarqFallbackUpdate_of_lt {K : ℕ} {u uHatPrev uHatCand : Fin K → ZMod 2}
    (h : hammingNorm (ceHarqErrorVec u uHatCand) < hammingNorm (ceHarqErrorVec u uHatPrev)) :
    ceHarqFallbackUpdate u uHatPrev uHatCand = uHatCand := by
  simp [ceHarqFallbackUpdate_def, h]

/-- When the candidate estimate does not reduce the number of bit errors
($|\mathbf{e}^{(i)}| \le |\mathbf{e}^{(i+1)}_{\mathrm{cand}}|$), `ceHarqFallbackUpdate` triggers
fallback and retains $\hat{\mathbf{u}}_{\mathrm{prev}}$. -/
theorem ceHarqFallbackUpdate_of_le {K : ℕ} {u uHatPrev uHatCand : Fin K → ZMod 2}
    (h : hammingNorm (ceHarqErrorVec u uHatPrev) ≤ hammingNorm (ceHarqErrorVec u uHatCand)) :
    ceHarqFallbackUpdate u uHatPrev uHatCand = uHatPrev := by
  simp [ceHarqFallbackUpdate_def, not_lt_of_ge h]

/-- In particular, whenever a MAC or entropy decoding error increases the error weight
($|\mathbf{e}^{(i+1)}_{\mathrm{cand}}| > |\mathbf{e}^{(i)}|$), `ceHarqFallbackUpdate` falls back to
$\hat{\mathbf{u}}_{\mathrm{prev}}$ and preserves the previous error vector $\mathbf{e}^{(i)}$. -/
theorem ceHarqFallbackUpdate_of_gt {K : ℕ} {u uHatPrev uHatCand : Fin K → ZMod 2}
    (h : hammingNorm (ceHarqErrorVec u uHatPrev) < hammingNorm (ceHarqErrorVec u uHatCand)) :
    ceHarqFallbackUpdate u uHatPrev uHatCand = uHatPrev ∧
      ceHarqErrorVec u (ceHarqFallbackUpdate u uHatPrev uHatCand) =
        ceHarqErrorVec u uHatPrev := by
  have hfb := ceHarqFallbackUpdate_of_le h.le
  exact ⟨hfb, by rw [hfb]⟩

@[simp, grind =] theorem ceHarqFallbackUpdate_self_left {K : ℕ} (u uHatCand : Fin K → ZMod 2) :
    ceHarqFallbackUpdate u u uHatCand = u := by
  apply ceHarqFallbackUpdate_of_le; simp

/-- Whenever a candidate CE update is accepted
($|\mathbf{e}^{(i+1)}_{\mathrm{cand}}| < |\mathbf{e}^{(i)}|$), the error Hamming weight strictly
decreases. -/
theorem hammingNorm_ceHarqErrorVec_ceHarqFallbackUpdate_lt_of_lt {K : ℕ}
    {u uHatPrev uHatCand : Fin K → ZMod 2}
    (h : hammingNorm (ceHarqErrorVec u uHatCand) < hammingNorm (ceHarqErrorVec u uHatPrev)) :
    hammingNorm (ceHarqErrorVec u (ceHarqFallbackUpdate u uHatPrev uHatCand)) <
      hammingNorm (ceHarqErrorVec u uHatPrev) := by
  rwa [ceHarqFallbackUpdate_of_lt h]

/-- Whenever a candidate CE update is accepted ($0 < K$), the normalized error sparsity
`ceHarqSparsity` strictly decreases. -/
theorem ceHarqSparsity_ceHarqFallbackUpdate_lt_of_lt {K : ℕ} (hK : 0 < K)
    {u uHatPrev uHatCand : Fin K → ZMod 2}
    (h : hammingNorm (ceHarqErrorVec u uHatCand) < hammingNorm (ceHarqErrorVec u uHatPrev)) :
    ceHarqSparsity (ceHarqErrorVec u (ceHarqFallbackUpdate u uHatPrev uHatCand)) <
      ceHarqSparsity (ceHarqErrorVec u uHatPrev) := by
  have hK_pos : (0 : ℝ) < K := by exact_mod_cast hK
  rw [ceHarqSparsity_def, ceHarqSparsity_def]
  exact div_lt_div_of_pos_right
    (by exact_mod_cast hammingNorm_ceHarqErrorVec_ceHarqFallbackUpdate_lt_of_lt h) hK_pos

/-- Under `ceHarqFallbackUpdate`, the residual error Hamming weight never increases. -/
theorem hammingNorm_ceHarqErrorVec_ceHarqFallbackUpdate_le {K : ℕ}
    (u uHatPrev uHatCand : Fin K → ZMod 2) :
    hammingNorm (ceHarqErrorVec u (ceHarqFallbackUpdate u uHatPrev uHatCand)) ≤
      hammingNorm (ceHarqErrorVec u uHatPrev) := by
  rw [ceHarqFallbackUpdate_def]
  split_ifs with h
  · exact h.le
  · exact le_rfl

/-- Under `ceHarqFallbackUpdate`, the normalized error sparsity `ceHarqSparsity` never increases. -/
theorem ceHarqSparsity_ceHarqFallbackUpdate_le {K : ℕ}
    (u uHatPrev uHatCand : Fin K → ZMod 2) :
    ceHarqSparsity (ceHarqErrorVec u (ceHarqFallbackUpdate u uHatPrev uHatCand)) ≤
      ceHarqSparsity (ceHarqErrorVec u uHatPrev) := by
  rw [ceHarqSparsity_def, ceHarqSparsity_def]
  exact div_le_div_of_nonneg_right
    (by exact_mod_cast hammingNorm_ceHarqErrorVec_ceHarqFallbackUpdate_le u uHatPrev uHatCand)
    (Nat.cast_nonneg K)

/-- Multi-round estimate trajectory under error-monitored fallback starting from initial estimate
$\hat{\mathbf{u}}^{(0)}$ and candidate estimates $\mathrm{cand}(t)$ at each retransmission round
$t$. -/
def ceHarqFallbackTrajectory {K : ℕ} (u uHat0 : Fin K → ZMod 2)
    (cand : ℕ → Fin K → ZMod 2) : ℕ → Fin K → ZMod 2
  | 0 => uHat0
  | t + 1 => ceHarqFallbackUpdate u (ceHarqFallbackTrajectory u uHat0 cand t) (cand t)

@[simp, grind =] lemma ceHarqFallbackTrajectory_zero {K : ℕ} (u uHat0 : Fin K → ZMod 2)
    (cand : ℕ → Fin K → ZMod 2) :
    ceHarqFallbackTrajectory u uHat0 cand 0 = uHat0 := by rfl

@[simp, grind =] lemma ceHarqFallbackTrajectory_succ {K : ℕ} (u uHat0 : Fin K → ZMod 2)
    (cand : ℕ → Fin K → ZMod 2) (t : ℕ) :
    ceHarqFallbackTrajectory u uHat0 cand (t + 1) =
      ceHarqFallbackUpdate u (ceHarqFallbackTrajectory u uHat0 cand t) (cand t) := by rfl

/-- Across any multi-round trajectory under `ceHarqFallbackUpdate`, the residual error Hamming
weight is monotonically non-increasing (`Antitone`). -/
theorem antitone_hammingNorm_ceHarqFallbackTrajectory {K : ℕ} (u uHat0 : Fin K → ZMod 2)
    (cand : ℕ → Fin K → ZMod 2) :
    Antitone (fun t ↦
      hammingNorm (ceHarqErrorVec u (ceHarqFallbackTrajectory u uHat0 cand t))) :=
  antitone_nat_of_succ_le fun t ↦
    hammingNorm_ceHarqErrorVec_ceHarqFallbackUpdate_le u
      (ceHarqFallbackTrajectory u uHat0 cand t) (cand t)

/-- Across any multi-round trajectory under `ceHarqFallbackUpdate`, the residual error sparsity
`ceHarqSparsity` is monotonically non-increasing (`Antitone`). -/
theorem antitone_ceHarqSparsity_ceHarqFallbackTrajectory {K : ℕ} (u uHat0 : Fin K → ZMod 2)
    (cand : ℕ → Fin K → ZMod 2) :
    Antitone (fun t ↦
      ceHarqSparsity (ceHarqErrorVec u (ceHarqFallbackTrajectory u uHat0 cand t))) :=
  antitone_nat_of_succ_le fun t ↦
    ceHarqSparsity_ceHarqFallbackUpdate_le u
      (ceHarqFallbackTrajectory u uHat0 cand t) (cand t)

/-- Active residual error vector after error-monitored fallback (`ce_harq_v2.tex` Section III-D,
lines 156–159): if the candidate error vector is strictly sparser, it becomes the active error
vector for iterative compression; otherwise fallback retains the previous error vector. -/
def ceHarqFallbackActiveError {K : ℕ} (u uHatPrev uHatCand : Fin K → ZMod 2) :
    Fin K → ZMod 2 :=
  ceHarqErrorVec u (ceHarqFallbackUpdate u uHatPrev uHatCand)

/-- Definitional unfolding of `ceHarqFallbackActiveError`. -/
lemma ceHarqFallbackActiveError_def {K : ℕ} (u uHatPrev uHatCand : Fin K → ZMod 2) :
    ceHarqFallbackActiveError u uHatPrev uHatCand =
      ceHarqErrorVec u (ceHarqFallbackUpdate u uHatPrev uHatCand) := by rfl

/-- When the candidate error vector is strictly sparser, `ceHarqFallbackActiveError` selects the
new error vector $\mathbf{u} \oplus \hat{\mathbf{u}}_{\mathrm{cand}}$. -/
theorem ceHarqFallbackActiveError_of_lt {K : ℕ} {u uHatPrev uHatCand : Fin K → ZMod 2}
    (h : hammingNorm (ceHarqErrorVec u uHatCand) < hammingNorm (ceHarqErrorVec u uHatPrev)) :
    ceHarqFallbackActiveError u uHatPrev uHatCand = ceHarqErrorVec u uHatCand := by
  rw [ceHarqFallbackActiveError_def, ceHarqFallbackUpdate_of_lt h]

/-- When fallback triggers ($|\mathbf{e}_{\mathrm{prev}}| \le |\mathbf{e}_{\mathrm{cand}}|$),
`ceHarqFallbackActiveError` selects the previous error vector
$\mathbf{u} \oplus \hat{\mathbf{u}}_{\mathrm{prev}}$ for retransmission. -/
theorem ceHarqFallbackActiveError_of_le {K : ℕ} {u uHatPrev uHatCand : Fin K → ZMod 2}
    (h : hammingNorm (ceHarqErrorVec u uHatPrev) ≤ hammingNorm (ceHarqErrorVec u uHatCand)) :
    ceHarqFallbackActiveError u uHatPrev uHatCand = ceHarqErrorVec u uHatPrev := by
  rw [ceHarqFallbackActiveError_def, ceHarqFallbackUpdate_of_le h]

/-- Physical codeword transmitted after error-monitored fallback: compresses and encodes
`ceHarqFallbackActiveError u uHatPrev uHatCand`. -/
def ceHarqFallbackTransmitCodeword {K L N : ℕ}
    (φAC : (Fin K → ZMod 2) → (Fin L → ZMod 2))
    (φMAC : (Fin L → ZMod 2) → (Fin K → ZMod 2))
    (φPHY : (Fin K → ZMod 2) → (Fin N → ZMod 2))
    (u uHatPrev uHatCand : Fin K → ZMod 2) : Fin N → ZMod 2 :=
  ceHarqTransmitCodeword .compressedError φAC φMAC φPHY u
    (ceHarqFallbackActiveError u uHatPrev uHatCand)

/-- When the candidate error vector is strictly sparser, `ceHarqFallbackTransmitCodeword` performs
iterative compression on the new error vector $\mathbf{e}_{\mathrm{cand}}$. -/
theorem ceHarqFallbackTransmitCodeword_of_lt {K L N : ℕ}
    (φAC : (Fin K → ZMod 2) → (Fin L → ZMod 2))
    (φMAC : (Fin L → ZMod 2) → (Fin K → ZMod 2))
    (φPHY : (Fin K → ZMod 2) → (Fin N → ZMod 2))
    {u uHatPrev uHatCand : Fin K → ZMod 2}
    (h : hammingNorm (ceHarqErrorVec u uHatCand) < hammingNorm (ceHarqErrorVec u uHatPrev)) :
    ceHarqFallbackTransmitCodeword φAC φMAC φPHY u uHatPrev uHatCand =
      ceHarqTransmitCodeword .compressedError φAC φMAC φPHY u (ceHarqErrorVec u uHatCand) := by
  rw [ceHarqFallbackTransmitCodeword, ceHarqFallbackActiveError_of_lt h]

/-- When fallback triggers ($|\mathbf{e}_{\mathrm{prev}}| \le |\mathbf{e}_{\mathrm{cand}}|$, in
particular when $|\mathbf{e}_{\mathrm{cand}}| > |\mathbf{e}_{\mathrm{prev}}|$),
`ceHarqFallbackTransmitCodeword` literally retransmits the codeword of the previous error vector
$\mathbf{e}_{\mathrm{prev}}$ rather than compressing $\mathbf{e}_{\mathrm{cand}}$. -/
theorem ceHarqFallbackTransmitCodeword_of_le {K L N : ℕ}
    (φAC : (Fin K → ZMod 2) → (Fin L → ZMod 2))
    (φMAC : (Fin L → ZMod 2) → (Fin K → ZMod 2))
    (φPHY : (Fin K → ZMod 2) → (Fin N → ZMod 2))
    {u uHatPrev uHatCand : Fin K → ZMod 2}
    (h : hammingNorm (ceHarqErrorVec u uHatPrev) ≤ hammingNorm (ceHarqErrorVec u uHatCand)) :
    ceHarqFallbackTransmitCodeword φAC φMAC φPHY u uHatPrev uHatCand =
      ceHarqTransmitCodeword .compressedError φAC φMAC φPHY u (ceHarqErrorVec u uHatPrev) := by
  rw [ceHarqFallbackTransmitCodeword, ceHarqFallbackActiveError_of_le h]

/-- Physical codeword transmitted at round $t$ along the error-monitored fallback trajectory
`ceHarqFallbackTrajectory`. -/
def ceHarqFallbackTrajectoryCodeword {K L N : ℕ}
    (φAC : (Fin K → ZMod 2) → (Fin L → ZMod 2))
    (φMAC : (Fin L → ZMod 2) → (Fin K → ZMod 2))
    (φPHY : (Fin K → ZMod 2) → (Fin N → ZMod 2))
    (u uHat0 : Fin K → ZMod 2) (cand : ℕ → Fin K → ZMod 2) (t : ℕ) : Fin N → ZMod 2 :=
  ceHarqTransmitCodeword .compressedError φAC φMAC φPHY u
    (ceHarqErrorVec u (ceHarqFallbackTrajectory u uHat0 cand t))

/-- Whenever step $t$ does not strictly reduce the error weight, round $t + 1$ of the fallback
trajectory physically retransmits the exact same codeword as round $t$. -/
theorem ceHarqFallbackTrajectoryCodeword_succ_of_le {K L N : ℕ}
    (φAC : (Fin K → ZMod 2) → (Fin L → ZMod 2))
    (φMAC : (Fin L → ZMod 2) → (Fin K → ZMod 2))
    (φPHY : (Fin K → ZMod 2) → (Fin N → ZMod 2))
    (u uHat0 : Fin K → ZMod 2) (cand : ℕ → Fin K → ZMod 2) {t : ℕ}
    (h : hammingNorm (ceHarqErrorVec u (ceHarqFallbackTrajectory u uHat0 cand t)) ≤
      hammingNorm (ceHarqErrorVec u (cand t))) :
    ceHarqFallbackTrajectoryCodeword φAC φMAC φPHY u uHat0 cand (t + 1) =
      ceHarqFallbackTrajectoryCodeword φAC φMAC φPHY u uHat0 cand t := by
  rw [ceHarqFallbackTrajectoryCodeword, ceHarqFallbackTrajectory_succ,
    ceHarqFallbackUpdate_of_le h]
  rfl

/-- Equal-SNR Chase combining (Maximal Ratio Combining average) across $m$ repeated transmissions
of the same codeword: $\bar{\mathbf{y}} = \frac{1}{m} \sum_{r=1}^m \mathbf{y}^{(r)}$. -/
def chaseCombineAvg {m N : ℕ} (ys : Fin m → Fin N → ℝ) : Fin N → ℝ :=
  fun j ↦ (∑ r : Fin m, ys r j) / (m : ℝ)

/-- Definitional unfolding of `chaseCombineAvg`. -/
lemma chaseCombineAvg_def {m N : ℕ} (ys : Fin m → Fin N → ℝ) :
    chaseCombineAvg ys = fun j ↦ (∑ r : Fin m, ys r j) / (m : ℝ) := by rfl

@[simp, grind =] lemma chaseCombineAvg_apply {m N : ℕ} (ys : Fin m → Fin N → ℝ) (j : Fin N) :
    chaseCombineAvg ys j = (∑ r : Fin m, ys r j) / (m : ℝ) := by rfl

/-- Chase combining $m \ge 1$ repeated AWGN transmissions of a fixed binary vector $\mathbf{x}$
preserves the signal component and averages the additive noise vectors. -/
theorem chaseCombineAvg_awgnChannelOutput {m N : ℕ} (hm : 0 < m)
    (x : Fin N → ZMod 2) (noise : Fin m → Fin N → ℝ) :
    chaseCombineAvg (fun r ↦ awgnChannelOutput x (noise r)) =
      awgnChannelOutput x (chaseCombineAvg noise) := by
  have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  ext j
  simp only [chaseCombineAvg_apply, awgnChannelOutput_apply, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_fin, nsmul_eq_mul, add_div, mul_div_cancel_left₀ _ hm_ne]

/-- Chase combining $m \ge 1$ repeated BPSK-modulated AWGN transmissions of a fixed binary vector
$\mathbf{x}$ preserves the BPSK signal component and averages the additive noise vectors. -/
theorem chaseCombineAvg_bpskAwgnChannelOutput {m N : ℕ} (hm : 0 < m)
    (x : Fin N → ZMod 2) (noise : Fin m → Fin N → ℝ) :
    chaseCombineAvg (fun r ↦ bpskAwgnChannelOutput x (noise r)) =
      bpskAwgnChannelOutput x (chaseCombineAvg noise) := by
  have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  ext j
  simp only [chaseCombineAvg_apply, bpskAwgnChannelOutput_apply, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_fin, nsmul_eq_mul, add_div, mul_div_cancel_left₀ _ hm_ne]

/-- If the Chase-combined noise average satisfies $|\bar{n}_j| < 1/2$ coordinatewise, hard
thresholding the Chase-combined $\{0,1\}$-AWGN output recovers the retransmitted vector
$\mathbf{x}$. -/
theorem hardThresholdVec_chaseCombineAvg_awgnChannelOutput {m N : ℕ} (hm : 0 < m)
    (x : Fin N → ZMod 2) (noise : Fin m → Fin N → ℝ)
    (hnoise : ∀ j : Fin N, |chaseCombineAvg noise j| < 1 / 2) :
    hardThresholdVec (chaseCombineAvg (fun r ↦ awgnChannelOutput x (noise r))) = x := by
  rw [chaseCombineAvg_awgnChannelOutput hm, hardThresholdVec_awgnChannelOutput x hnoise]

/-- If the Chase-combined noise average satisfies $|\bar{n}_j| < 1$ coordinatewise, BPSK hard
thresholding the Chase-combined BPSK-AWGN output recovers the retransmitted vector $\mathbf{x}$. -/
theorem bpskHardThresholdVec_chaseCombineAvg_bpskAwgnChannelOutput {m N : ℕ} (hm : 0 < m)
    (x : Fin N → ZMod 2) (noise : Fin m → Fin N → ℝ)
    (hnoise : ∀ j : Fin N, |chaseCombineAvg noise j| < 1) :
    bpskHardThresholdVec (chaseCombineAvg (fun r ↦ bpskAwgnChannelOutput x (noise r))) = x := by
  rw [chaseCombineAvg_bpskAwgnChannelOutput hm,
    bpskHardThresholdVec_bpskAwgnChannelOutput x hnoise]

/-- **Chase-combined fallback exact recovery**: when fallback triggers
($|\mathbf{e}_{\mathrm{prev}}| \le |\mathbf{e}_{\mathrm{cand}}|$) and the transmitter repeats
the previous error codeword `ceHarqFallbackTransmitCodeword φAC φMAC φPHY u uHatPrev uHatCand`
over $m \ge 1$ AWGN rounds, if PHY decoding on the Chase-combined observation recovers the
MAC codeword, then two-stage CE decoding recovers the true message $\mathbf{u}$ exactly. -/
theorem ceHarqFallbackChaseCombine_exact_recovery {m K L N : ℕ} (hm : 0 < m)
    (φAC : (Fin K → ZMod 2) → (Fin L → ZMod 2))
    (φMAC : (Fin L → ZMod 2) → (Fin K → ZMod 2))
    (φPHY : (Fin K → ZMod 2) → (Fin N → ZMod 2))
    (ψPHY : (Fin N → ℝ) → (Fin K → ZMod 2))
    (ψMAC : (Fin K → ZMod 2) → (Fin L → ZMod 2))
    (ψAC : (Fin L → ZMod 2) → (Fin K → ZMod 2))
    {u uHatPrev uHatCand : Fin K → ZMod 2}
    (hfb : hammingNorm (ceHarqErrorVec u uHatPrev) ≤ hammingNorm (ceHarqErrorVec u uHatCand))
    (noise : Fin m → Fin N → ℝ)
    (hPHY : ψPHY (awgnChannelOutput
      (ceHarqTransmitCodeword .compressedError φAC φMAC φPHY u (ceHarqErrorVec u uHatPrev))
      (chaseCombineAvg noise)) = φMAC (φAC (ceHarqErrorVec u uHatPrev)))
    (hMAC : ψMAC (φMAC (φAC (ceHarqErrorVec u uHatPrev))) = φAC (ceHarqErrorVec u uHatPrev))
    (hAC : ψAC (φAC (ceHarqErrorVec u uHatPrev)) = ceHarqErrorVec u uHatPrev) :
    ceHarqDecodeRound .compressedError ψMAC ψAC uHatPrev
      (ψPHY (chaseCombineAvg (fun r ↦
        awgnChannelOutput
          (ceHarqFallbackTransmitCodeword φAC φMAC φPHY u uHatPrev uHatCand)
          (noise r)))) = u := by
  rw [ceHarqFallbackTransmitCodeword_of_le φAC φMAC φPHY hfb,
    chaseCombineAvg_awgnChannelOutput hm, hPHY]
  exact (ceHarqDecodeRound_compressedError_exact_recovery
    φAC ψMAC ψAC u uHatPrev _ (by rw [hMAC]) hAC).1

/-- BPSK variant of `ceHarqFallbackChaseCombine_exact_recovery`. -/
theorem ceHarqFallbackChaseCombine_bpsk_exact_recovery {m K L N : ℕ} (hm : 0 < m)
    (φAC : (Fin K → ZMod 2) → (Fin L → ZMod 2))
    (φMAC : (Fin L → ZMod 2) → (Fin K → ZMod 2))
    (φPHY : (Fin K → ZMod 2) → (Fin N → ZMod 2))
    (ψPHY : (Fin N → ℝ) → (Fin K → ZMod 2))
    (ψMAC : (Fin K → ZMod 2) → (Fin L → ZMod 2))
    (ψAC : (Fin L → ZMod 2) → (Fin K → ZMod 2))
    {u uHatPrev uHatCand : Fin K → ZMod 2}
    (hfb : hammingNorm (ceHarqErrorVec u uHatPrev) ≤ hammingNorm (ceHarqErrorVec u uHatCand))
    (noise : Fin m → Fin N → ℝ)
    (hPHY : ψPHY (bpskAwgnChannelOutput
      (ceHarqTransmitCodeword .compressedError φAC φMAC φPHY u (ceHarqErrorVec u uHatPrev))
      (chaseCombineAvg noise)) = φMAC (φAC (ceHarqErrorVec u uHatPrev)))
    (hMAC : ψMAC (φMAC (φAC (ceHarqErrorVec u uHatPrev))) = φAC (ceHarqErrorVec u uHatPrev))
    (hAC : ψAC (φAC (ceHarqErrorVec u uHatPrev)) = ceHarqErrorVec u uHatPrev) :
    ceHarqDecodeRound .compressedError ψMAC ψAC uHatPrev
      (ψPHY (chaseCombineAvg (fun r ↦
        bpskAwgnChannelOutput
          (ceHarqFallbackTransmitCodeword φAC φMAC φPHY u uHatPrev uHatCand)
          (noise r)))) = u := by
  rw [ceHarqFallbackTransmitCodeword_of_le φAC φMAC φPHY hfb,
    chaseCombineAvg_bpskAwgnChannelOutput hm, hPHY]
  exact (ceHarqDecodeRound_compressedError_exact_recovery
    φAC ψMAC ψAC u uHatPrev _ (by rw [hMAC]) hAC).1

end FallbackMechanism

/-! ### Section 5: Bridge to `BlockFeedbackRound` -/

section BlockFeedbackRoundBridge

/-- Fixed-mode `BlockFeedbackRound` instantiation for CE-HARQ, pairing `ceHarqTransmitCodeword`
(Section III-B, Equation (4)) with `ceHarqDecodeRound` (Section III-C). -/
def ceHarqModeRound {K L N : ℕ} (mode : CeHarqMode)
    (φAC : (Fin K → ZMod 2) → (Fin L → ZMod 2))
    (φMAC : (Fin L → ZMod 2) → (Fin K → ZMod 2))
    (φPHY : (Fin K → ZMod 2) → (Fin N → ZMod 2))
    (ψPHY : (Fin N → ℝ) → (Fin K → ZMod 2))
    (ψMAC : (Fin K → ZMod 2) → (Fin L → ZMod 2))
    (ψAC : (Fin L → ZMod 2) → (Fin K → ZMod 2)) :
    BlockFeedbackRound K N where
  encoder u uHatPrev :=
    ceHarqTransmitCodeword mode φAC φMAC φPHY u (ceHarqErrorVec u uHatPrev)
  decoder y uHatPrev :=
    ceHarqDecodeRound mode ψMAC ψAC uHatPrev (ψPHY y)

/-- Definitional unfolding of `ceHarqModeRound`. -/
lemma ceHarqModeRound_def {K L N : ℕ} (mode : CeHarqMode)
    (φAC : (Fin K → ZMod 2) → (Fin L → ZMod 2))
    (φMAC : (Fin L → ZMod 2) → (Fin K → ZMod 2))
    (φPHY : (Fin K → ZMod 2) → (Fin N → ZMod 2))
    (ψPHY : (Fin N → ℝ) → (Fin K → ZMod 2))
    (ψMAC : (Fin K → ZMod 2) → (Fin L → ZMod 2))
    (ψAC : (Fin L → ZMod 2) → (Fin K → ZMod 2)) :
    ceHarqModeRound mode φAC φMAC φPHY ψPHY ψMAC ψAC =
      { encoder := fun u uHatPrev ↦
          ceHarqTransmitCodeword mode φAC φMAC φPHY u (ceHarqErrorVec u uHatPrev)
        decoder := fun y uHatPrev ↦
          ceHarqDecodeRound mode ψMAC ψAC uHatPrev (ψPHY y) } := by rfl

@[simp, grind =] lemma ceHarqModeRound_encoder {K L N : ℕ} (mode : CeHarqMode)
    (φAC : (Fin K → ZMod 2) → (Fin L → ZMod 2))
    (φMAC : (Fin L → ZMod 2) → (Fin K → ZMod 2))
    (φPHY : (Fin K → ZMod 2) → (Fin N → ZMod 2))
    (ψPHY : (Fin N → ℝ) → (Fin K → ZMod 2))
    (ψMAC : (Fin K → ZMod 2) → (Fin L → ZMod 2))
    (ψAC : (Fin L → ZMod 2) → (Fin K → ZMod 2))
    (u uHatPrev : Fin K → ZMod 2) :
    (ceHarqModeRound mode φAC φMAC φPHY ψPHY ψMAC ψAC).encoder u uHatPrev =
      ceHarqTransmitCodeword mode φAC φMAC φPHY u (ceHarqErrorVec u uHatPrev) := by rfl

@[simp, grind =] lemma ceHarqModeRound_decoder {K L N : ℕ} (mode : CeHarqMode)
    (φAC : (Fin K → ZMod 2) → (Fin L → ZMod 2))
    (φMAC : (Fin L → ZMod 2) → (Fin K → ZMod 2))
    (φPHY : (Fin K → ZMod 2) → (Fin N → ZMod 2))
    (ψPHY : (Fin N → ℝ) → (Fin K → ZMod 2))
    (ψMAC : (Fin K → ZMod 2) → (Fin L → ZMod 2))
    (ψAC : (Fin L → ZMod 2) → (Fin K → ZMod 2))
    (y : Fin N → ℝ) (uHatPrev : Fin K → ZMod 2) :
    (ceHarqModeRound mode φAC φMAC φPHY ψPHY ψMAC ψAC).decoder y uHatPrev =
      ceHarqDecodeRound mode ψMAC ψAC uHatPrev (ψPHY y) := by rfl

/-- Adaptive CE-HARQ `BlockFeedbackRound` instantiation combining the sparsity-selected encoder
`φPHY ∘ ceHarqAdaptivePhyInput` (Section III-A–B) with the two-stage decoder `ceHarqDecodeRound`
(Section III-C). -/
def ceHarqAdaptiveRound {K L N : ℕ} (τStar : ℝ)
    (φAC : (Fin K → ZMod 2) → (Fin L → ZMod 2))
    (φMAC : (Fin L → ZMod 2) → (Fin K → ZMod 2))
    (φPHY : (Fin K → ZMod 2) → (Fin N → ZMod 2))
    (ψPHY : (Fin N → ℝ) → (Fin K → ZMod 2))
    (ψMAC : (Fin K → ZMod 2) → (Fin L → ZMod 2))
    (ψAC : (Fin L → ZMod 2) → (Fin K → ZMod 2))
    (rxMode : (Fin N → ℝ) → (Fin K → ZMod 2) → CeHarqMode) :
    BlockFeedbackRound K N where
  encoder u uHatPrev :=
    φPHY (ceHarqAdaptivePhyInput τStar φAC φMAC u uHatPrev)
  decoder y uHatPrev :=
    ceHarqDecodeRound (rxMode y uHatPrev) ψMAC ψAC uHatPrev (ψPHY y)

/-- Definitional unfolding of `ceHarqAdaptiveRound`. -/
lemma ceHarqAdaptiveRound_def {K L N : ℕ} (τStar : ℝ)
    (φAC : (Fin K → ZMod 2) → (Fin L → ZMod 2))
    (φMAC : (Fin L → ZMod 2) → (Fin K → ZMod 2))
    (φPHY : (Fin K → ZMod 2) → (Fin N → ZMod 2))
    (ψPHY : (Fin N → ℝ) → (Fin K → ZMod 2))
    (ψMAC : (Fin K → ZMod 2) → (Fin L → ZMod 2))
    (ψAC : (Fin L → ZMod 2) → (Fin K → ZMod 2))
    (rxMode : (Fin N → ℝ) → (Fin K → ZMod 2) → CeHarqMode) :
    ceHarqAdaptiveRound τStar φAC φMAC φPHY ψPHY ψMAC ψAC rxMode =
      { encoder := fun u uHatPrev ↦
          φPHY (ceHarqAdaptivePhyInput τStar φAC φMAC u uHatPrev)
        decoder := fun y uHatPrev ↦
          ceHarqDecodeRound (rxMode y uHatPrev) ψMAC ψAC uHatPrev (ψPHY y) } := by rfl

@[simp, grind =] lemma ceHarqAdaptiveRound_encoder {K L N : ℕ} (τStar : ℝ)
    (φAC : (Fin K → ZMod 2) → (Fin L → ZMod 2))
    (φMAC : (Fin L → ZMod 2) → (Fin K → ZMod 2))
    (φPHY : (Fin K → ZMod 2) → (Fin N → ZMod 2))
    (ψPHY : (Fin N → ℝ) → (Fin K → ZMod 2))
    (ψMAC : (Fin K → ZMod 2) → (Fin L → ZMod 2))
    (ψAC : (Fin L → ZMod 2) → (Fin K → ZMod 2))
    (rxMode : (Fin N → ℝ) → (Fin K → ZMod 2) → CeHarqMode)
    (u uHatPrev : Fin K → ZMod 2) :
    (ceHarqAdaptiveRound τStar φAC φMAC φPHY ψPHY ψMAC ψAC rxMode).encoder u uHatPrev =
      φPHY (ceHarqAdaptivePhyInput τStar φAC φMAC u uHatPrev) := by rfl

@[simp, grind =] lemma ceHarqAdaptiveRound_decoder {K L N : ℕ} (τStar : ℝ)
    (φAC : (Fin K → ZMod 2) → (Fin L → ZMod 2))
    (φMAC : (Fin L → ZMod 2) → (Fin K → ZMod 2))
    (φPHY : (Fin K → ZMod 2) → (Fin N → ZMod 2))
    (ψPHY : (Fin N → ℝ) → (Fin K → ZMod 2))
    (ψMAC : (Fin K → ZMod 2) → (Fin L → ZMod 2))
    (ψAC : (Fin L → ZMod 2) → (Fin K → ZMod 2))
    (rxMode : (Fin N → ℝ) → (Fin K → ZMod 2) → CeHarqMode)
    (y : Fin N → ℝ) (uHatPrev : Fin K → ZMod 2) :
    (ceHarqAdaptiveRound τStar φAC φMAC φPHY ψPHY ψMAC ψAC rxMode).decoder y uHatPrev =
      ceHarqDecodeRound (rxMode y uHatPrev) ψMAC ψAC uHatPrev (ψPHY y) := by rfl

/-- Single-step AWGN transition of `ceHarqModeRound` in `.compressedError` mode achieves exact
message recovery $\hat{\mathbf{u}}^{(i)} = \mathbf{u}$ whenever the PHY, MAC, and entropy
decoders invert their corresponding encoders on $\mathbf{e}^{(i-1)} = \mathbf{u} \oplus
\hat{\mathbf{u}}^{(i-1)}$. -/
theorem blockFeedbackStep_ceHarqModeRound_compressedError_exact_recovery {K L N : ℕ}
    (φAC : (Fin K → ZMod 2) → (Fin L → ZMod 2))
    (φMAC : (Fin L → ZMod 2) → (Fin K → ZMod 2))
    (φPHY : (Fin K → ZMod 2) → (Fin N → ZMod 2))
    (ψPHY : (Fin N → ℝ) → (Fin K → ZMod 2))
    (ψMAC : (Fin K → ZMod 2) → (Fin L → ZMod 2))
    (ψAC : (Fin L → ZMod 2) → (Fin K → ZMod 2))
    (u uHatPrev : Fin K → ZMod 2) (noise : Fin N → ℝ)
    (hPHY : ψPHY (awgnChannelOutput
      (ceHarqTransmitCodeword .compressedError φAC φMAC φPHY u (ceHarqErrorVec u uHatPrev))
      noise) = ceHarqPhyInput .compressedError φAC φMAC u (ceHarqErrorVec u uHatPrev))
    (hMAC : ψMAC (φMAC (φAC (ceHarqErrorVec u uHatPrev))) = φAC (ceHarqErrorVec u uHatPrev))
    (hAC : ψAC (φAC (ceHarqErrorVec u uHatPrev)) = ceHarqErrorVec u uHatPrev) :
    blockFeedbackStep (ceHarqModeRound .compressedError φAC φMAC φPHY ψPHY ψMAC ψAC)
      u uHatPrev noise = u := by
  rw [blockFeedbackStep_def, ceHarqModeRound_encoder, ceHarqModeRound_decoder]
  exact (ceHarqDecodeRound_transmitCodeword_exact_recovery
    φAC φMAC φPHY ψPHY ψMAC ψAC u uHatPrev _ hPHY hMAC hAC).1

/-- **Bridge theorem for `ceHarqAdaptiveRound`**: across one AWGN block-feedback step, when the
receiver's mode selection matches `ceHarqSelectMode τStar (ceHarqErrorVec u uHatPrev)`, PHY
decoding recovers the adaptive PHY input, and MAC/entropy decoding invert compression on
$\mathbf{e}^{(i-1)}$, `blockFeedbackStep` recovers $\mathbf{u}$ in both `.harq` and
`.compressedError` modes. -/
theorem blockFeedbackStep_ceHarqAdaptiveRound_exact_recovery {K L N : ℕ} (τStar : ℝ)
    (φAC : (Fin K → ZMod 2) → (Fin L → ZMod 2))
    (φMAC : (Fin L → ZMod 2) → (Fin K → ZMod 2))
    (φPHY : (Fin K → ZMod 2) → (Fin N → ZMod 2))
    (ψPHY : (Fin N → ℝ) → (Fin K → ZMod 2))
    (ψMAC : (Fin K → ZMod 2) → (Fin L → ZMod 2))
    (ψAC : (Fin L → ZMod 2) → (Fin K → ZMod 2))
    (rxMode : (Fin N → ℝ) → (Fin K → ZMod 2) → CeHarqMode)
    (u uHatPrev : Fin K → ZMod 2) (noise : Fin N → ℝ)
    (hMode : rxMode
      (awgnChannelOutput (φPHY (ceHarqAdaptivePhyInput τStar φAC φMAC u uHatPrev)) noise)
      uHatPrev = ceHarqSelectMode τStar (ceHarqErrorVec u uHatPrev))
    (hPHY : ψPHY
      (awgnChannelOutput (φPHY (ceHarqAdaptivePhyInput τStar φAC φMAC u uHatPrev)) noise) =
      ceHarqAdaptivePhyInput τStar φAC φMAC u uHatPrev)
    (hMAC : ψMAC (φMAC (φAC (ceHarqErrorVec u uHatPrev))) = φAC (ceHarqErrorVec u uHatPrev))
    (hAC : ψAC (φAC (ceHarqErrorVec u uHatPrev)) = ceHarqErrorVec u uHatPrev) :
    blockFeedbackStep
      (ceHarqAdaptiveRound τStar φAC φMAC φPHY ψPHY ψMAC ψAC rxMode)
      u uHatPrev noise = u := by
  rw [blockFeedbackStep_def, ceHarqAdaptiveRound_encoder, ceHarqAdaptiveRound_decoder,
    hMode, hPHY, ceHarqAdaptivePhyInput_def]
  cases ceHarqSelectMode τStar (ceHarqErrorVec u uHatPrev) with
  | harq => rfl
  | compressedError =>
    exact (ceHarqDecodeRound_compressedError_exact_recovery
      φAC ψMAC ψAC u uHatPrev _ hMAC hAC).1

end BlockFeedbackRoundBridge

end Papers.arxiv_2302_10170

end
