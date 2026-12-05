module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Kearney, Carlos A Perez-Delgado,
   "Quantum Blockchain Miners Provide Massive Energy Savings", arXiv:2306.03321,
   https://arxiv.org/abs/2306.03321. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Error-Correction Overhead and Concatenated Shor Code Threshold Analysis

This module formalizes the error-correction step count, bit-erasure scaling, and concatenated
9-qubit Shor `[[9, 1, 3]]` fault-tolerance analysis from `arXiv:2306.03321` (*Quantum Blockchain
Miners Provide Massive Energy Savings*, Section 2 `main.tex:101-103` and Section 3 Eq. (2)
`main.tex:190-218`):

- **Target count and Grover iteration budget** (`main.tex:190-200`):
  `M = maxTarget / Difficulty`, `t = √(N / M)`, and logical gate count `E = t * g`.
- **Error-correction step count** (Eq. (2), `main.tex:204-211`):
  `ECSteps = √(N / (maxTarget / Difficulty)) * g * d`.
- **Erased-bit count for `n`-layer concatenated ECC** (`main.tex:216-218`):
  `erasedBits = ECSteps * c ^ n + q`, specializing at `ECSteps = 0` to the constant `q` bits
  erased on measurement of a non-ECC NISQ miner (`main.tex:186`).
- **9-qubit Shor `[[9, 1, 3]]` concatenated error suppression** (`main.tex:101-103`):
  exact single-block failure probability `p₁(p) = 1 - (1 - p)^9 - 9 p (1 - p)^8`, binomial
  expansion, quadratic upper bound `p₁(p) ≤ 36 p²`, doubly exponential multi-layer suppression
  `p_L(p) ≤ (1 / 36) * (36 p)^(2^L)` below the `1 / 36` threshold, Bernoulli union bound over
  `S` EC steps, and an exact formalization-note witness showing that physical error rate `p = 0.1`
  exceeds the 9-qubit Shor single-block pseudo-threshold.

## Main definitions

- `methodologyTargetCount`: `M = maxTarget / difficulty` (`main.tex:192`).
- `groverIterations`: `t = √(N / M)` (`main.tex:196`).
- `totalLogicalGates`: `E = t * g` (`main.tex:200`).
- `ecSteps`: Eq. (2) `ECSteps = √(N / (maxTarget / difficulty)) * g * d` (`main.tex:209-211`).
- `erasedBits`: `ECSteps * c ^ layers + q` (`main.tex:217`).
- `shorLogicalFail` and `shorConcatFail`: single-layer and `L`-layer concatenated 9-qubit Shor
  code logical block failure probabilities.

## Main results

- `ecSteps_eq_mul_sqrt` and `ecSteps_strictMono_difficulty`: algebraic simplification and strict
  monotonicity of Eq. (2) in mining difficulty.
- `erasedBits_strictMono_layers` and `erasedBits_ratio_lt`: strict growth and per-layer scaling
  bounded above by `c`.
- `shorLogicalFail_eq_sum_choose` and `shorLogicalFail_le_36_mul_sq`: exact binomial sum and
  quadratic upper bound for the 9-qubit Shor code.
- `shorConcatFail_le_doubly_exp`: doubly exponential error suppression below `p ≤ 1 / 36`.
- `shor_pointOne_exceeds_pseudothreshold`: formalization-note proof that `p = 0.1` lies above
  the 9-qubit Shor single-block pseudo-threshold.
-/

public section

namespace Papers.arxiv_2306_03321

/-! ### Equation (2) and Bit-Erasure Scaling (`main.tex:190-218`) -/

/-- Number of target hashes `M = maxTarget / difficulty` in the Methodology model
(`main.tex:192`). -/
@[expose] noncomputable def methodologyTargetCount (maxTarget difficulty : ℝ) : ℝ :=
  maxTarget / difficulty

/-- Target count `M = maxTarget / difficulty` is strictly positive for positive `maxTarget` and
`difficulty`. -/
theorem methodologyTargetCount_pos {maxTarget difficulty : ℝ}
    (hm : 0 < maxTarget) (hd : 0 < difficulty) :
    0 < methodologyTargetCount maxTarget difficulty :=
  div_pos hm hd

/-- At unit difficulty `difficulty = 1`, the target count equals `maxTarget`. -/
theorem methodologyTargetCount_one (maxTarget : ℝ) :
    methodologyTargetCount maxTarget 1 = maxTarget := by
  simp [methodologyTargetCount]

/-- Increasing mining difficulty strictly decreases the target count
`M = maxTarget / difficulty`. -/
theorem methodologyTargetCount_strictAnti {maxTarget d₁ d₂ : ℝ}
    (hm : 0 < maxTarget) (hd₁ : 0 < d₁) (hlt : d₁ < d₂) :
    methodologyTargetCount maxTarget d₂ < methodologyTargetCount maxTarget d₁ := by
  simp only [methodologyTargetCount]
  exact div_lt_div_of_pos_left hm hd₁ hlt

/-- Number of Grover iterations `t = √(N / M)` (`main.tex:196`) where
`M = maxTarget / difficulty`. -/
@[expose] noncomputable def groverIterations (N maxTarget difficulty : ℝ) : ℝ :=
  Real.sqrt (N / methodologyTargetCount maxTarget difficulty)

/-- Algebraic simplification `√(N / (maxTarget / difficulty)) = √(N * difficulty / maxTarget)`. -/
theorem groverIterations_eq_sqrt_mul_div {N maxTarget difficulty : ℝ}
    (hm : maxTarget ≠ 0) (hd : difficulty ≠ 0) :
    groverIterations N maxTarget difficulty = Real.sqrt (N * difficulty / maxTarget) := by
  simp only [groverIterations, methodologyTargetCount]
  congr 1
  field_simp [hm, hd]

/-- Grover iteration count is strictly positive for positive `N`, `maxTarget`, and `difficulty`. -/
theorem groverIterations_pos {N maxTarget difficulty : ℝ}
    (hN : 0 < N) (hm : 0 < maxTarget) (hd : 0 < difficulty) :
    0 < groverIterations N maxTarget difficulty :=
  Real.sqrt_pos.mpr (div_pos hN (methodologyTargetCount_pos hm hd))

/-- Increasing difficulty strictly increases the required number of Grover iterations. -/
theorem groverIterations_strictMono_difficulty {N maxTarget d₁ d₂ : ℝ}
    (hN : 0 < N) (hm : 0 < maxTarget) (hd₁ : 0 < d₁) (hlt : d₁ < d₂) :
    groverIterations N maxTarget d₁ < groverIterations N maxTarget d₂ := by
  have hd₂ : 0 < d₂ := lt_trans hd₁ hlt
  rw [groverIterations_eq_sqrt_mul_div hm.ne' hd₁.ne',
    groverIterations_eq_sqrt_mul_div hm.ne' hd₂.ne']
  apply Real.sqrt_lt_sqrt (by positivity)
  have hmul : N * d₁ < N * d₂ := mul_lt_mul_of_pos_left hlt hN
  exact div_lt_div_of_pos_right hmul hm

/-- Total number of error-corrected logical gates `E = t * g` per mined block (`main.tex:200`). -/
@[expose] noncomputable def totalLogicalGates (N maxTarget difficulty g : ℝ) : ℝ :=
  groverIterations N maxTarget difficulty * g

/-- Total number of error-correction steps per block mined, Equation (2) (`main.tex:204-211`):
`ECSteps = √(N / (maxTarget / Difficulty)) * g * d`. -/
@[expose] noncomputable def ecSteps (N maxTarget difficulty g d : ℝ) : ℝ :=
  totalLogicalGates N maxTarget difficulty g * d

/-- Explicit form of Equation (2) (`main.tex:209-211`):
`ECSteps = √(N * Difficulty / maxTarget) * g * d`. -/
theorem ecSteps_eq_mul_sqrt {N maxTarget difficulty g d : ℝ}
    (hm : maxTarget ≠ 0) (hd : difficulty ≠ 0) :
    ecSteps N maxTarget difficulty g d =
      Real.sqrt (N * difficulty / maxTarget) * g * d := by
  simp only [ecSteps, totalLogicalGates, groverIterations_eq_sqrt_mul_div hm hd]

/-- Equation (2) yields a strictly positive EC-step count for positive parameters. -/
theorem ecSteps_pos {N maxTarget difficulty g d : ℝ}
    (hN : 0 < N) (hm : 0 < maxTarget) (hd : 0 < difficulty) (hg : 0 < g) (hdepth : 0 < d) :
    0 < ecSteps N maxTarget difficulty g d :=
  mul_pos (mul_pos (groverIterations_pos hN hm hd) hg) hdepth

/-- Equation (2) is strictly increasing in mining difficulty. -/
theorem ecSteps_strictMono_difficulty {N maxTarget d₁ d₂ g d : ℝ}
    (hN : 0 < N) (hm : 0 < maxTarget) (hd₁ : 0 < d₁) (hlt : d₁ < d₂)
    (hg : 0 < g) (hdepth : 0 < d) :
    ecSteps N maxTarget d₁ g d < ecSteps N maxTarget d₂ g d := by
  simp only [ecSteps, totalLogicalGates]
  exact mul_lt_mul_of_pos_right
    (mul_lt_mul_of_pos_right (groverIterations_strictMono_difficulty hN hm hd₁ hlt) hg) hdepth

/-- Total bits erased during execution and measurement of a quantum miner (`main.tex:217`):
`erasedBits = ECSteps * c ^ layers + q`, where `c` is the number of syndrome measurements per
EC round (`c = 12` for the Shor protocol in `main.tex:216`), `layers` is the concatenation depth,
and `q` is the number of data qubits measured at completion (`q = 512`). Setting `steps = 0`
recovers the non-ECC NISQ miner erasure `q` (`main.tex:186`). -/
@[expose] def erasedBits (steps c : ℝ) (layers : ℕ) (q : ℝ) : ℝ :=
  steps * c ^ layers + q

/-- With zero error-correction steps (non-ECC NISQ miner, `main.tex:186`), the erased bit count
equals `q` independently of `c` and `layers`. -/
@[simp] theorem erasedBits_zero_steps (c : ℝ) (layers : ℕ) (q : ℝ) :
    erasedBits 0 c layers q = q := by
  simp [erasedBits]

/-- Single-layer ECC bit erasure equals `steps * c + q` (`main.tex:217-218`). -/
theorem erasedBits_one_layer (steps c q : ℝ) :
    erasedBits steps c 1 q = steps * c + q := by
  simp [erasedBits]

/-- Two-layer ECC bit erasure equals `steps * c ^ 2 + q` (`main.tex:217-218`). -/
theorem erasedBits_two_layers (steps c q : ℝ) :
    erasedBits steps c 2 q = steps * c ^ 2 + q := by
  simp [erasedBits]

/-- Erased bit count is strictly positive for nonnegative `steps`, `c`, and positive `q`. -/
theorem erasedBits_pos {steps c q : ℝ} {layers : ℕ}
    (hs : 0 ≤ steps) (hc : 0 ≤ c) (hq : 0 < q) :
    0 < erasedBits steps c layers q := by
  have h1 : 0 ≤ steps * c ^ layers := mul_nonneg hs (pow_nonneg hc layers)
  simp only [erasedBits]
  linarith

/-- Each additional layer of concatenation multiplies the error-correction erasure overhead
`erasedBits - q` by exactly `c`. -/
theorem erasedBits_succ_sub (steps c : ℝ) (layers : ℕ) (q : ℝ) :
    erasedBits steps c (layers + 1) q - q = c * (erasedBits steps c layers q - q) := by
  simp only [erasedBits, pow_succ]
  ring

/-- For `steps > 0` and `c > 1`, adding an ECC concatenation layer strictly increases the number
of erased bits. -/
theorem erasedBits_strictMono_layers {steps c q : ℝ} {n₁ n₂ : ℕ}
    (hs : 0 < steps) (hc : 1 < c) (hlt : n₁ < n₂) :
    erasedBits steps c n₁ q < erasedBits steps c n₂ q := by
  simp only [erasedBits]
  have hpow : c ^ n₁ < c ^ n₂ := pow_lt_pow_right₀ hc hlt
  linarith [mul_lt_mul_of_pos_left hpow hs]

/-- For `steps > 0`, `c > 1`, and `q > 0`, adding one concatenation layer increases total erased
bits by a factor strictly less than `c` (approaching `c` as `steps * c^n ≫ q`). -/
theorem erasedBits_ratio_lt {steps c q : ℝ} {layers : ℕ}
    (hs : 0 < steps) (hc : 1 < c) (hq : 0 < q) :
    erasedBits steps c (layers + 1) q / erasedBits steps c layers q < c := by
  have hden : 0 < erasedBits steps c layers q :=
    erasedBits_pos hs.le (by linarith) hq
  rw [div_lt_iff₀ hden]
  have hdiff : c * erasedBits steps c layers q - erasedBits steps c (layers + 1) q =
      (c - 1) * q := by
    simp only [erasedBits, pow_succ]
    ring
  have hpos : 0 < (c - 1) * q := mul_pos (by linarith) hq
  linarith

/-! ### Concatenated 9-Qubit Shor Code Fault-Tolerance Analysis (`main.tex:101-103`) -/

/-- Exact single-block logical failure probability of the 9-qubit distance-3 Shor code under
independent physical qubit error probability `p`: a block fails iff at least `2` of the `9`
physical qubits suffer errors, so `p₁(p) = 1 - (1 - p)^9 - 9 p (1 - p)^8`. -/
@[expose] def shorLogicalFail (p : ℝ) : ℝ :=
  1 - (1 - p) ^ 9 - 9 * p * (1 - p) ^ 8

/-- Exact binomial expansion of the 9-qubit Shor block failure probability as the probability of
`k ∈ {2, ..., 9}` physical qubit errors. -/
theorem shorLogicalFail_eq_sum_choose (p : ℝ) :
    shorLogicalFail p =
      ∑ k ∈ Finset.Icc 2 9, (Nat.choose 9 k : ℝ) * p ^ k * (1 - p) ^ (9 - k) := by
  have hbin : (p + (1 - p)) ^ 9 =
      ∑ k ∈ Finset.range 10, p ^ k * (1 - p) ^ (9 - k) * (Nat.choose 9 k : ℝ) :=
    add_pow p (1 - p) 9
  have hone : (p + (1 - p)) ^ 9 = 1 := by ring
  rw [hone] at hbin
  have hrange : (Finset.range 10 : Finset ℕ) =
      insert 0 (insert 1 (Finset.Icc 2 9)) := by decide
  rw [hrange, Finset.sum_insert (by decide), Finset.sum_insert (by decide)] at hbin
  have h0 : p ^ 0 * (1 - p) ^ (9 - 0) * (Nat.choose 9 0 : ℝ) = (1 - p) ^ 9 := by norm_num
  have h1 : p ^ 1 * (1 - p) ^ (9 - 1) * (Nat.choose 9 1 : ℝ) = 9 * p * (1 - p) ^ 8 := by
    norm_num; ring
  rw [h0, h1] at hbin
  have hsum : ∑ k ∈ Finset.Icc 2 9, p ^ k * (1 - p) ^ (9 - k) * (Nat.choose 9 k : ℝ) =
      ∑ k ∈ Finset.Icc 2 9, (Nat.choose 9 k : ℝ) * p ^ k * (1 - p) ^ (9 - k) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [hsum] at hbin
  simp only [shorLogicalFail]
  linarith

/-- For `p ∈ [0, 1]`, the 9-qubit Shor logical failure probability is nonnegative. -/
theorem shorLogicalFail_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ shorLogicalFail p := by
  rw [shorLogicalFail_eq_sum_choose]
  refine Finset.sum_nonneg fun k _ ↦ ?_
  have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  positivity

/-- For `p ∈ [0, 1]`, the 9-qubit Shor logical failure probability is at most `1`. -/
theorem shorLogicalFail_le_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    shorLogicalFail p ≤ 1 := by
  have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  have hterm : 0 ≤ (1 - p) ^ 9 + 9 * p * (1 - p) ^ 8 := by positivity
  simp only [shorLogicalFail]
  linarith

/-- Quadratic upper bound `p₁(p) ≤ 36 p² = C(9, 2) p²` for the 9-qubit Shor code for all
`p ∈ [0, 1]`. -/
theorem shorLogicalFail_le_36_mul_sq {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    shorLogicalFail p ≤ 36 * p ^ 2 := by
  have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  have hdiff : 36 * p ^ 2 - shorLogicalFail p =
      p ^ 3 * (168 * (1 - p) ^ 6 + 630 * p * (1 - p) ^ 5 + 1134 * p ^ 2 * (1 - p) ^ 4 +
        1176 * p ^ 3 * (1 - p) ^ 3 + 720 * p ^ 4 * (1 - p) ^ 2 +
        243 * p ^ 5 * (1 - p) + 35 * p ^ 6) := by
    simp only [shorLogicalFail]
    ring
  have hnonneg : 0 ≤ 36 * p ^ 2 - shorLogicalFail p := by
    rw [hdiff]
    positivity
  linarith

/-- Logical failure probability after `layers` levels of concatenated 9-qubit Shor encoding:
`p_L(p) = shorLogicalFail^[L] p`. -/
@[expose] def shorConcatFail (layers : ℕ) (p : ℝ) : ℝ :=
  shorLogicalFail^[layers] p

@[simp] theorem shorConcatFail_zero (p : ℝ) :
    shorConcatFail 0 p = p :=
  rfl

@[simp] theorem shorConcatFail_succ (layers : ℕ) (p : ℝ) :
    shorConcatFail (layers + 1) p = shorLogicalFail (shorConcatFail layers p) :=
  Function.iterate_succ_apply' shorLogicalFail layers p

/-- Concatenated Shor failure probability stays in `[0, 1]` whenever `p ∈ [0, 1]`. -/
theorem shorConcatFail_mem_Icc (layers : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ shorConcatFail layers p ∧ shorConcatFail layers p ≤ 1 := by
  induction layers with
  | zero => exact ⟨hp0, hp1⟩
  | succ n ih =>
    rw [shorConcatFail_succ]
    exact ⟨shorLogicalFail_nonneg ih.1 ih.2, shorLogicalFail_le_one ih.1 ih.2⟩

/-- **Doubly exponential error suppression below the `1 / 36` threshold**: for any physical
error rate `0 ≤ p ≤ 1 / 36` and any concatenation depth `layers`,
`p_L(p) ≤ (1 / 36) * (36 * p) ^ (2 ^ layers)`. -/
theorem shorConcatFail_le_doubly_exp (layers : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hth : 36 * p ≤ 1) :
    shorConcatFail layers p ≤ (1 / 36 : ℝ) * (36 * p) ^ (2 ^ layers) := by
  have hp1 : p ≤ 1 := by linarith
  induction layers with
  | zero =>
    simp only [shorConcatFail_zero, pow_zero, pow_one]
    linarith
  | succ n ih =>
    rw [shorConcatFail_succ]
    have hmem := shorConcatFail_mem_Icc n hp0 hp1
    have hstep : shorLogicalFail (shorConcatFail n p) ≤ 36 * (shorConcatFail n p) ^ 2 :=
      shorLogicalFail_le_36_mul_sq hmem.1 hmem.2
    have hsq : (shorConcatFail n p) ^ 2 ≤ ((1 / 36 : ℝ) * (36 * p) ^ (2 ^ n)) ^ 2 :=
      pow_le_pow_left₀ hmem.1 ih 2
    have hmul : 36 * ((1 / 36 : ℝ) * (36 * p) ^ (2 ^ n)) ^ 2 =
        (1 / 36 : ℝ) * (36 * p) ^ (2 ^ (n + 1)) := by
      rw [mul_pow, ← pow_mul, show 2 ^ n * 2 = 2 ^ (n + 1) by ring]
      ring
    linarith

/-- Union-bound (Bernoulli) lower bound on circuit completion probability over `S` independent
error-correction steps with per-step logical failure rate `pL ≤ 1`. -/
theorem circuitSuccessProb_ge_one_sub_mul (S : ℕ) {pL : ℝ} (hp1 : pL ≤ 1) :
    1 - (S : ℝ) * pL ≤ (1 - pL) ^ S := by
  induction S with
  | zero => simp
  | succ n ih =>
    have h1p : 0 ≤ 1 - pL := sub_nonneg.mpr hp1
    have hmul : (1 - (n : ℝ) * pL) * (1 - pL) ≤ (1 - pL) ^ n * (1 - pL) :=
      mul_le_mul_of_nonneg_right ih h1p
    have hquad : 0 ≤ (n : ℝ) * pL ^ 2 := by positivity
    push_cast
    rw [pow_succ]
    nlinarith

/-- **Sub-threshold suppression witness**: at physical error rate `p = 1 / 100` (well below the
9-qubit Shor pseudo-threshold), each concatenation layer strictly reduces the logical failure
probability: `p₂(0.01) < p₁(0.01) < 0.01`. -/
theorem shor_subthreshold_suppression :
    shorConcatFail 2 (1 / 100) < shorLogicalFail (1 / 100) ∧
      shorLogicalFail (1 / 100) < (1 / 100 : ℝ) := by
  simp only [shorConcatFail, Function.iterate_succ, Function.iterate_zero, Function.comp_apply,
    id_eq, shorLogicalFail]
  norm_num

/-- **Formalization note on Section 2 (`main.tex:101`)**: under the standard independent-error
9-qubit Shor `[[9, 1, 3]]` block model, a physical error rate of `p = 0.1` exceeds the single-block
pseudo-threshold (`≈ 0.0323`), so single-layer and two-layer Shor concatenation *increase* logical
failure probability (`p₁(0.1) > 0.22 > 0.1` and `p₂(0.1) > 0.63 > p₁(0.1)`). -/
theorem shor_pointOne_exceeds_pseudothreshold :
    (22 / 100 : ℝ) < shorLogicalFail (1 / 10) ∧
      shorLogicalFail (1 / 10) < shorConcatFail 2 (1 / 10) ∧
      (63 / 100 : ℝ) < shorConcatFail 2 (1 / 10) := by
  simp only [shorConcatFail, Function.iterate_succ, Function.iterate_zero, Function.comp_apply,
    id_eq, shorLogicalFail]
  norm_num

end Papers.arxiv_2306_03321
