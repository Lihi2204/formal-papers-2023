module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Millichap, Yeeka Yau, "An
   artificial neural network approach to finding the key length of the Vigenère cipher",
   arXiv:2312.09956, https://arxiv.org/abs/2312.09956. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_09956.Defs
public import Papers.arxiv_2312_09956.IndexOfCoincidence
public import Papers.arxiv_2312_09956.Twist
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Matrix.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Statistical Features and Feedforward Neural Network Architecture (`arXiv:2312.09956`)

Formalizes Sections 2.4, 3.1, and 3.3 of Millichap and Yau (`arXiv:2312.09956`):

* Matthews's `H(ℳ)` (Hi-7) and `Δ(ℳ)` (Δ-7) frequency statistics (§2.4, `main.tex:181`;
  Table 1 items 12–13 / Table 4 items 8–9).
* Shannon's first-order information entropy `H₁(ℳ) = -∑ f_i log₂(f_i)` (§2.4, `main.tex:184`;
  Table 1 item 14).
* Feedforward Neural Network (FFNN) neuron activation Equation (3) (`main.tex:212–214`), ReLU,
  Softmax, categorical cross-entropy, the final 77–128–128–23 classifier architecture
  (`main.tex:388–389`), and the 77-dimensional Table 4 feature extractor (`main.tex:390–405`).

## Main results

* `matthewsDelta_nonneg`, `matthewsDelta_le_matthewsH`, `matthewsH_le_100`,
  `matthewsH_eq_100_of_le_7`, `matthewsDelta_eq_100_of_le_7`, and substitution invariance.
* `shannonEntropy1_nonneg`, `shannonEntropy1_le_logb_26` (Gibbs upper bound),
  `shannonEntropy1_const`, `shannonEntropy1_eq_logb_26_of_uniform`, and substitution invariance.
* `softmax_pos`, `softmax_sum_eq_one`, `softmax_le_one`, `softmax_shift_invariant`, and
  `categoricalCrossEntropy_nonneg`.
* `KeyLengthFFNN.eval_pos`, `KeyLengthFFNN.eval_sum_eq_one`, `predictedKeyLength_mem_Icc`,
  `finalFeatureVector_caesarShift`, and `KeyLengthFFNN.eval_finalFeatureVector_caesarShift`.
* `nondegenerate_vigenere_pipeline_witness`: end-to-end non-degenerate witness on a length-240
  ciphertext encrypted with a 5-letter distinct keyword.
-/

public section

namespace Papers.arxiv_2312_09956

/-! ### Section 2.4: Matthews's `H` and `Δ` Statistics -/

/-- Matthews's `H(ℳ)` (Hi-7, §2.4 `main.tex:181`): sum of percentage frequencies of the seven
most common letters in `M`. -/
noncomputable def matthewsH {N : ℕ} (M : Fin N → ZMod 26) : ℝ :=
  100 * topKSum M 7

/-- Matthews's `Δ(ℳ)` (Δ-7, §2.4 `main.tex:181`): difference between the sum of percentage
frequencies of the seven most common letters and the seven least common letters in `M`. -/
noncomputable def matthewsDelta {N : ℕ} (M : Fin N → ZMod 26) : ℝ :=
  100 * (topKSum M 7 - bottomKSum M 7)

/-- Matthews's `Δ(ℳ)` is always nonnegative. -/
theorem matthewsDelta_nonneg {N : ℕ} (M : Fin N → ZMod 26) :
    0 ≤ matthewsDelta M := by
  rw [matthewsDelta]
  have h := bottomKSum_le_topKSum (by omega : 7 ≤ 13) M
  linarith

/-- Matthews's `Δ(ℳ)` is bounded above by `H(ℳ)`. -/
theorem matthewsDelta_le_matthewsH {N : ℕ} (M : Fin N → ZMod 26) :
    matthewsDelta M ≤ matthewsH M := by
  rw [matthewsDelta, matthewsH]
  have h := bottomKSum_nonneg M 7
  linarith

/-- For any nonempty text, `H(ℳ) ≤ 100`. -/
theorem matthewsH_le_100 {N : ℕ} (hN : 0 < N) (M : Fin N → ZMod 26) :
    matthewsH M ≤ 100 := by
  rw [matthewsH]
  have h := topKSum_le_one hN M 7
  linarith

/-- Substitution invariance of Matthews's `H(ℳ)`. -/
theorem matthewsH_comp_equiv {N : ℕ} (σ : Equiv.Perm (ZMod 26)) (M : Fin N → ZMod 26) :
    matthewsH (σ ∘ M) = matthewsH M := by
  simp only [matthewsH, topKSum_comp_equiv]

/-- Substitution invariance of Matthews's `Δ(ℳ)`. -/
theorem matthewsDelta_comp_equiv {N : ℕ} (σ : Equiv.Perm (ZMod 26)) (M : Fin N → ZMod 26) :
    matthewsDelta (σ ∘ M) = matthewsDelta M := by
  simp only [matthewsDelta, topKSum_comp_equiv, bottomKSum_comp_equiv]

/-- Caesar-shift invariance of Matthews's `H(ℳ)`. -/
theorem matthewsH_caesarShift {N : ℕ} (s : ZMod 26) (M : Fin N → ZMod 26) :
    matthewsH (caesarShift s M) = matthewsH M := by
  rw [caesarShift_eq_comp_addRight]
  exact matthewsH_comp_equiv _ M

/-- Caesar-shift invariance of Matthews's `Δ(ℳ)`. -/
theorem matthewsDelta_caesarShift {N : ℕ} (s : ZMod 26) (M : Fin N → ZMod 26) :
    matthewsDelta (caesarShift s M) = matthewsDelta M := by
  rw [caesarShift_eq_comp_addRight]
  exact matthewsDelta_comp_equiv _ M

/-- For any nonempty text of length at most `7`, `H(ℳ) = 100`. -/
theorem matthewsH_eq_100_of_le_7 {N : ℕ} (hN0 : 0 < N) (hN7 : N ≤ 7) (M : Fin N → ZMod 26) :
    matthewsH M = 100 := by
  rw [matthewsH, topKSum_eq_one_of_le hN0 hN7 (by omega)]
  norm_num

/-- For any nonempty text of length at most `7`, `Δ(ℳ) = 100`. -/
theorem matthewsDelta_eq_100_of_le_7 {N : ℕ} (hN0 : 0 < N) (hN7 : N ≤ 7)
    (M : Fin N → ZMod 26) :
    matthewsDelta M = 100 := by
  have htop : topKSum M 7 = 1 := topKSum_eq_one_of_le hN0 hN7 (by omega) M
  have hsum : topKSum M 7 + bottomKSum M 7 ≤ 1 :=
    topKSum_add_bottomKSum_le_one hN0 (by omega) M
  have hbot_nonneg : 0 ≤ bottomKSum M 7 := bottomKSum_nonneg M 7
  have hbot : bottomKSum M 7 = 0 := by linarith
  rw [matthewsDelta, htop, hbot]
  norm_num

/-! ### Section 2.4: Shannon First-Order Entropy -/

/-- Shannon's first-order entropy `H₁(ℳ) = -∑_{a} f_a log₂(f_a)` (§2.4, `main.tex:184`),
where `f_a = relFreq M a` and `0 * log₂ 0 = 0` via `Real.logb 2 0 = 0`. -/
noncomputable def shannonEntropy1 {N : ℕ} (M : Fin N → ZMod 26) : ℝ :=
  -∑ a : ZMod 26, relFreq M a * Real.logb 2 (relFreq M a)

/-- Shannon's first-order entropy is always nonnegative: `0 ≤ H₁(ℳ)`. -/
theorem shannonEntropy1_nonneg {N : ℕ} (M : Fin N → ZMod 26) :
    0 ≤ shannonEntropy1 M := by
  rw [shannonEntropy1, neg_nonneg]
  refine Finset.sum_nonpos fun a _ ↦ ?_
  have h0 : 0 ≤ relFreq M a := relFreq_nonneg M a
  have h1 : relFreq M a ≤ 1 := relFreq_le_one M a
  rcases eq_or_lt_of_le h0 with hz | hpos
  · rw [← hz, zero_mul]
  · have hlog : Real.logb 2 (relFreq M a) ≤ 0 :=
      Real.logb_nonpos (by norm_num) hpos.le h1
    exact mul_nonpos_of_nonneg_of_nonpos hpos.le hlog

/-- Gibbs upper bound on Shannon's first-order entropy over the 26-letter alphabet:
for any nonempty text `M`, `H₁(ℳ) ≤ log₂ 26`. -/
theorem shannonEntropy1_le_logb_26 {N : ℕ} (hN : 0 < N) (M : Fin N → ZMod 26) :
    shannonEntropy1 M ≤ Real.logb 2 26 := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h26_pos : (0 : ℝ) < 26 := by norm_num
  have hpoint : ∀ a : ZMod 26,
      26 * relFreq M a - 1 ≤
        26 * relFreq M a * Real.log 26 + 26 * (relFreq M a * Real.log (relFreq M a)) := by
    intro a
    have hp0 : 0 ≤ relFreq M a := relFreq_nonneg M a
    rcases eq_or_lt_of_le hp0 with hz | hp_pos
    · rw [← hz]
      norm_num
    · have hineq := Real.self_sub_one_le_mul_log (show 0 ≤ 26 * relFreq M a by positivity)
      rw [Real.log_mul h26_pos.ne' hp_pos.ne'] at hineq
      linarith
  have hsum_ineq :
      ∑ a : ZMod 26, (26 * relFreq M a - 1) ≤
        ∑ a : ZMod 26,
          (26 * relFreq M a * Real.log 26 + 26 * (relFreq M a * Real.log (relFreq M a))) :=
    Finset.sum_le_sum fun a _ ↦ hpoint a
  have hlhs : ∑ a : ZMod 26, (26 * relFreq M a - 1) = 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_relFreq hN, Finset.sum_const,
      Finset.card_univ, ZMod.card, nsmul_eq_mul]
    norm_num
  have hrhs :
      ∑ a : ZMod 26,
          (26 * relFreq M a * Real.log 26 + 26 * (relFreq M a * Real.log (relFreq M a))) =
        26 * (Real.log 26 + ∑ a : ZMod 26, relFreq M a * Real.log (relFreq M a)) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have hfirst :
        ∑ a : ZMod 26, 26 * relFreq M a * Real.log 26 = 26 * Real.log 26 := by
      have hrew :
          ∑ a : ZMod 26, 26 * relFreq M a * Real.log 26 =
            (26 * Real.log 26) * ∑ a : ZMod 26, relFreq M a := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ by ring
      rw [hrew, sum_relFreq hN, mul_one]
    rw [hfirst]
    ring
  rw [hlhs, hrhs] at hsum_ineq
  have hnat : -(∑ a : ZMod 26, relFreq M a * Real.log (relFreq M a)) ≤ Real.log 26 := by
    linarith
  have hconv :
      shannonEntropy1 M =
        -(∑ a : ZMod 26, relFreq M a * Real.log (relFreq M a)) / Real.log 2 := by
    rw [shannonEntropy1, neg_div]
    congr 1
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Real.logb, mul_div_assoc]
  rw [hconv, Real.logb]
  exact div_le_div_of_nonneg_right hnat hlog2_pos.le

/-- Shannon's first-order entropy is invariant under monoalphabetic substitutions. -/
theorem shannonEntropy1_comp_equiv {N : ℕ} (σ : Equiv.Perm (ZMod 26)) (M : Fin N → ZMod 26) :
    shannonEntropy1 (σ ∘ M) = shannonEntropy1 M := by
  simp only [shannonEntropy1]
  congr 1
  refine Fintype.sum_equiv σ.symm _ _ fun a ↦ ?_
  rw [relFreq_comp_equiv_apply]

/-- Shannon's first-order entropy is invariant under monoalphabetic Caesar shifts. -/
theorem shannonEntropy1_caesarShift {N : ℕ} (s : ZMod 26) (M : Fin N → ZMod 26) :
    shannonEntropy1 (caesarShift s M) = shannonEntropy1 M := by
  rw [caesarShift_eq_comp_addRight]
  exact shannonEntropy1_comp_equiv _ M

/-- A constant nonempty text has zero Shannon first-order entropy. -/
theorem shannonEntropy1_const {N : ℕ} (hN : 0 < N) (c : ZMod 26) :
    shannonEntropy1 (fun _ : Fin N ↦ c) = 0 := by
  rw [shannonEntropy1]
  have hsum : ∑ a : ZMod 26,
      relFreq (fun _ : Fin N ↦ c) a * Real.logb 2 (relFreq (fun _ : Fin N ↦ c) a) = 0 := by
    rw [Finset.sum_eq_single c]
    · have h1 : relFreq (fun _ : Fin N ↦ c) c = 1 := by
        rw [relFreq_eq_div, letterCount_eq_card]
        have hNne : N ≠ 0 := Nat.ne_of_gt hN
        simp [hNne]
      rw [h1, Real.logb_one, mul_zero]
    · intro a _ hac
      have h0 : relFreq (fun _ : Fin N ↦ c) a = 0 := by
        rw [relFreq_eq_div, letterCount_eq_card]
        have hemp : Finset.univ.filter (fun _ : Fin N ↦ c = a) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro _ _
          exact Ne.symm hac
        simp [hemp]
      rw [h0, zero_mul]
    · intro hnot; exact (hnot (Finset.mem_univ c)).elim
  rw [hsum, neg_zero]

/-- A perfectly uniform text achieves the maximum Shannon first-order entropy `log₂ 26`. -/
theorem shannonEntropy1_eq_logb_26_of_uniform {N c : ℕ} (hc : 0 < c) (M : Fin N → ZMod 26)
    (hunif : ∀ a : ZMod 26, letterCount M a = c) :
    shannonEntropy1 M = Real.logb 2 26 := by
  have hN_eq : N = 26 * c := by
    have h := sum_letterCount M
    simp only [hunif, Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul] at h
    exact h.symm
  have hc_ne : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hc)
  have hrel : ∀ a : ZMod 26, relFreq M a = (26 : ℝ)⁻¹ := by
    intro a
    rw [relFreq_eq_div, hunif a, hN_eq]
    push_cast
    field_simp [hc_ne]
  rw [shannonEntropy1]
  simp only [hrel, Real.logb_inv, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  ring

/-! ### Sections 3.1 & 3.3: Feedforward Neural Network Architecture and Features -/

/-- Single-neuron activation formula (§3.1 Equation (3), `main.tex:212–214`):
`a_n = h(∑_{i=1}^{k} w_i a_i + b_n)`. -/
def neuronActivation {k : ℕ} (h : ℝ → ℝ) (w a : Fin k → ℝ) (b : ℝ) : ℝ :=
  h ((∑ i : Fin k, w i * a i) + b)

/-- Fully connected feedforward layer applying `neuronActivation` to each output neuron
(§3.1, `main.tex:210–216`). -/
def denseLayer {dIn dOut : ℕ} (h : ℝ → ℝ) (W : Matrix (Fin dOut) (Fin dIn) ℝ)
    (b : Fin dOut → ℝ) (x : Fin dIn → ℝ) : Fin dOut → ℝ :=
  fun i ↦ neuronActivation h (W i) x (b i)

/-- Rectified Linear Unit (ReLU) hidden-layer activation (§3.3, `main.tex:315,389`). -/
def relu (x : ℝ) : ℝ := max 0 x

/-- ReLU is always nonnegative. -/
theorem relu_nonneg (x : ℝ) : 0 ≤ relu x :=
  le_max_left 0 x

/-- ReLU acts as the identity on nonnegative inputs. -/
theorem relu_eq_self_of_nonneg {x : ℝ} (hx : 0 ≤ x) : relu x = x :=
  max_eq_right hx

/-- Softmax output-layer activation (§3.3, `main.tex:315,389`):
`softmax(z)_i = exp(z_i) / ∑_j exp(z_j)`. -/
noncomputable def softmax {d : ℕ} (z : Fin d → ℝ) : Fin d → ℝ :=
  fun i ↦ Real.exp (z i) / ∑ j : Fin d, Real.exp (z j)

private theorem sum_exp_pos {d : ℕ} [NeZero d] (z : Fin d → ℝ) :
    0 < ∑ j : Fin d, Real.exp (z j) :=
  Finset.sum_pos (fun j _ ↦ Real.exp_pos (z j)) Finset.univ_nonempty

/-- Every entry of `softmax z` is strictly positive. -/
theorem softmax_pos {d : ℕ} [NeZero d] (z : Fin d → ℝ) (i : Fin d) :
    0 < softmax z i :=
  div_pos (Real.exp_pos (z i)) (sum_exp_pos z)

/-- The entries of `softmax z` sum to `1`, forming a probability distribution over the `d`
categories (§3.1 `main.tex:268`). -/
theorem softmax_sum_eq_one {d : ℕ} [NeZero d] (z : Fin d → ℝ) :
    ∑ i : Fin d, softmax z i = 1 := by
  simp only [softmax, ← Finset.sum_div]
  exact div_self (sum_exp_pos z).ne'

/-- Every entry of `softmax z` is at most `1`. -/
theorem softmax_le_one {d : ℕ} [NeZero d] (z : Fin d → ℝ) (i : Fin d) :
    softmax z i ≤ 1 := by
  rw [softmax, div_le_one (sum_exp_pos z)]
  exact Finset.single_le_sum (fun j _ ↦ (Real.exp_pos (z j)).le) (Finset.mem_univ i)

/-- Adding a constant shift to all logits leaves `softmax` invariant. -/
theorem softmax_shift_invariant {d : ℕ} (z : Fin d → ℝ) (c : ℝ) :
    softmax (fun i ↦ z i + c) = softmax z := by
  funext i
  simp only [softmax, Real.exp_add, ← Finset.sum_mul]
  exact mul_div_mul_right _ _ (Real.exp_pos c).ne'

/-- Categorical cross-entropy loss (§3.3, `main.tex:315,389`):
`L(yTrue, yPred) = -∑_i yTrue_i log(yPred_i)`. -/
noncomputable def categoricalCrossEntropy {d : ℕ} (yTrue yPred : Fin d → ℝ) : ℝ :=
  -∑ i : Fin d, yTrue i * Real.log (yPred i)

/-- Categorical cross-entropy is nonnegative whenever `yTrue ≥ 0` and `0 < yPred ≤ 1`. -/
theorem categoricalCrossEntropy_nonneg {d : ℕ} (yTrue yPred : Fin d → ℝ)
    (htrue : ∀ i, 0 ≤ yTrue i) (hpos : ∀ i, 0 < yPred i) (hle : ∀ i, yPred i ≤ 1) :
    0 ≤ categoricalCrossEntropy yTrue yPred := by
  rw [categoricalCrossEntropy, neg_nonneg]
  refine Finset.sum_nonpos fun i _ ↦ ?_
  exact mul_nonpos_of_nonneg_of_nonpos (htrue i) (Real.log_nonpos (hpos i).le (hle i))

/-- Final feedforward neural network architecture from Section 3.3 (`main.tex:388–389`):
input layer of `77` features, two ReLU hidden layers of `128` neurons each, and a `23`-neuron
Softmax output layer corresponding to candidate key lengths `3` through `25`. -/
@[ext]
structure KeyLengthFFNN where
  /-- Weights from the 77-feature input layer to the first 128-neuron hidden layer. -/
  W1 : Matrix (Fin 128) (Fin 77) ℝ
  /-- Biases for the first 128-neuron hidden layer. -/
  b1 : Fin 128 → ℝ
  /-- Weights from the first hidden layer to the second 128-neuron hidden layer. -/
  W2 : Matrix (Fin 128) (Fin 128) ℝ
  /-- Biases for the second 128-neuron hidden layer. -/
  b2 : Fin 128 → ℝ
  /-- Weights from the second hidden layer to the 23-neuron output layer. -/
  W3 : Matrix (Fin 23) (Fin 128) ℝ
  /-- Biases for the 23-neuron output layer. -/
  b3 : Fin 23 → ℝ

/-- Forward pass `f(x; W, B)` of the final 77–128–128–23 classifier (§3.1 `main.tex:268`,
§3.3 `main.tex:388–389`): two ReLU dense layers followed by an affine layer and Softmax. -/
noncomputable def KeyLengthFFNN.eval (net : KeyLengthFFNN) (x : Fin 77 → ℝ) : Fin 23 → ℝ :=
  let h1 := denseLayer relu net.W1 net.b1 x
  let h2 := denseLayer relu net.W2 net.b2 h1
  let logits := denseLayer id net.W3 net.b3 h2
  softmax logits

/-- Every output probability of `KeyLengthFFNN.eval` is strictly positive. -/
theorem KeyLengthFFNN.eval_pos (net : KeyLengthFFNN) (x : Fin 77 → ℝ) (i : Fin 23) :
    0 < net.eval x i :=
  softmax_pos _ i

/-- The 23 class probabilities produced by `KeyLengthFFNN.eval` sum to `1`. -/
theorem KeyLengthFFNN.eval_sum_eq_one (net : KeyLengthFFNN) (x : Fin 77 → ℝ) :
    ∑ i : Fin 23, net.eval x i = 1 :=
  softmax_sum_eq_one _

/-- Every output probability of `KeyLengthFFNN.eval` is at most `1`. -/
theorem KeyLengthFFNN.eval_le_one (net : KeyLengthFFNN) (x : Fin 77 → ℝ) (i : Fin 23) :
    net.eval x i ≤ 1 :=
  softmax_le_one _ i

private noncomputable def argmaxClass (probs : Fin 23 → ℝ) : Fin 23 :=
  Classical.choose (Finset.exists_max_image Finset.univ probs Finset.univ_nonempty)

private theorem argmaxClass_spec (probs : Fin 23 → ℝ) (j : Fin 23) :
    probs j ≤ probs (argmaxClass probs) :=
  (Classical.choose_spec
    (Finset.exists_max_image Finset.univ probs Finset.univ_nonempty)).2 j (Finset.mem_univ j)

/-- Key length in `{3, …, 25}` predicted by taking a class index maximizing the 23-class
output probability vector (§3.3, `main.tex:315,388`). -/
noncomputable def predictedKeyLength (probs : Fin 23 → ℝ) : ℕ :=
  (argmaxClass probs).1 + 3

/-- Every predicted key length lies in the paper's target range `3 ≤ k ≤ 25`. -/
theorem predictedKeyLength_mem_Icc (probs : Fin 23 → ℝ) :
    3 ≤ predictedKeyLength probs ∧ predictedKeyLength probs ≤ 25 := by
  have hlt : (argmaxClass probs).1 < 23 := (argmaxClass probs).2
  rw [predictedKeyLength]
  omega

/-- The class corresponding to `predictedKeyLength probs` achieves the maximum output
probability among all 23 key-length classes. -/
theorem predictedKeyLength_maximizes (probs : Fin 23 → ℝ) (j : Fin 23) :
    probs j ≤ probs ⟨predictedKeyLength probs - 3, by
      have h := predictedKeyLength_mem_Icc probs
      omega⟩ := by
  have heq : (⟨predictedKeyLength probs - 3, by
      have h := predictedKeyLength_mem_Icc probs
      omega⟩ : Fin 23) = argmaxClass probs := by
    apply Fin.ext
    simp [predictedKeyLength]
  rw [heq]
  exact argmaxClass_spec probs j

/-- Exact 77-feature input vector of the final model in Table 4 (`main.tex:388–405`):
* index `0`: ciphertext length `N`,
* index `1`: repeated 3/4-gram indicator (`1` if `hasRepeatedSeq M`, else `0`),
* index `2`: `IC(ℳ)`,
* index `3`: `icEnglish` (`0.066`),
* indices `4..27`: `T⁺(ℳ, m)` for `2 ≤ m ≤ 25` (`24` features),
* indices `28..51`: `T⁺⁺(ℳ, m)` for `2 ≤ m ≤ 25` (`24` features),
* indices `52..74`: average coset IC for `3 ≤ m ≤ 25` (`23` features),
* index `75`: `H(ℳ)` (Hi-7),
* index `76`: `Δ(ℳ)` (Δ-7). -/
noncomputable def finalFeatureVector {N : ℕ} (M : Fin N → ZMod 26) : Fin 77 → ℝ := by
  classical
  exact fun i ↦
    if i.1 = 0 then (N : ℝ)
    else if i.1 = 1 then (if hasRepeatedSeq M then 1 else 0)
    else if i.1 = 2 then indexOfCoincidence M
    else if i.1 = 3 then icEnglish
    else if i.1 < 28 then twistPlusIndex M (i.1 - 2)
    else if i.1 < 52 then twistPlusPlusIndex M (i.1 - 26)
    else if i.1 < 75 then avgCosetIC M (i.1 - 49)
    else if i.1 = 75 then matthewsH M
    else matthewsDelta M

/-- Every component of the 77-dimensional Table 4 feature vector is invariant under
monoalphabetic Caesar shifts. -/
theorem finalFeatureVector_caesarShift {N : ℕ} (s : ZMod 26) (M : Fin N → ZMod 26) :
    finalFeatureVector (caesarShift s M) = finalFeatureVector M := by
  classical
  funext i
  simp only [finalFeatureVector, hasRepeatedSeq_caesarShift, indexOfCoincidence_caesarShift,
    twistPlusIndex_caesarShift, twistPlusPlusIndex_caesarShift, avgCosetIC_caesarShift,
    matthewsH_caesarShift, matthewsDelta_caesarShift]

/-- Any trained instance of the paper's 77–128–128–23 classifier assigns identical class
probabilities to a text and any monoalphabetic shift of that text. -/
theorem KeyLengthFFNN.eval_finalFeatureVector_caesarShift (net : KeyLengthFFNN)
    {N : ℕ} (s : ZMod 26) (M : Fin N → ZMod 26) :
    net.eval (finalFeatureVector (caesarShift s M)) = net.eval (finalFeatureVector M) := by
  rw [finalFeatureVector_caesarShift]

/-! ### End-to-End Non-Degenerate Intended-Domain Witness -/

/-- Non-degenerate joint witness inside the paper's experimental domain (`N = 240 ∈ [200, 500]`,
distinct 5-letter keyword `k = 5 ∈ [3, 25]`, non-constant plaintext, non-zero `KeyLengthFFNN`)
simultaneously witnessing Vigenère invertibility, Babbage–Kasiski trigram alignment, coset IC
and twist preservation at `m = 5`, twist saturation at `m = 21 > 240 / 12`, `T⁺⁺` vanishing at
`m = 22`, and valid FFNN simplex prediction in `[3, 25]`. -/
theorem nondegenerate_vigenere_pipeline_witness :
    ∃ (M : Fin 240 → ZMod 26) (key : Fin 5 → ZMod 26) (net : KeyLengthFFNN),
      (∃ i j : Fin 240, M i ≠ M j) ∧
      Function.Injective key ∧
      vigenereDecrypt (by omega : 0 < 5) (vigenereEncrypt (by omega : 0 < 5) M key) key = M ∧
      HasRepeatedNGram (vigenereEncrypt (by omega : 0 < 5) M key) 3 ⟨0, by omega⟩ ⟨5, by omega⟩ ∧
      avgCosetIC (vigenereEncrypt (by omega : 0 < 5) M key) 5 = avgCosetIC M 5 ∧
      twistIndex (vigenereEncrypt (by omega : 0 < 5) M key) 5 = twistIndex M 5 ∧
      twistIndex (vigenereEncrypt (by omega : 0 < 5) M key) 21 = 100 ∧
      twistPlusPlusIndex (vigenereEncrypt (by omega : 0 < 5) M key) 22 = 0 ∧
      (∀ c : Fin 23, 0 < net.eval (finalFeatureVector
        (vigenereEncrypt (by omega : 0 < 5) M key)) c) ∧
      (∑ c : Fin 23, net.eval (finalFeatureVector
        (vigenereEncrypt (by omega : 0 < 5) M key)) c = 1) ∧
      (3 ≤ predictedKeyLength (net.eval (finalFeatureVector
        (vigenereEncrypt (by omega : 0 < 5) M key))) ∧
       predictedKeyLength (net.eval (finalFeatureVector
        (vigenereEncrypt (by omega : 0 < 5) M key))) ≤ 25) := by
  let M : Fin 240 → ZMod 26 := fun i ↦ ((i.1 % 5 : ℕ) : ZMod 26)
  let key : Fin 5 → ZMod 26 := fun j ↦ ((2 * j.1 + 1 : ℕ) : ZMod 26)
  let net : KeyLengthFFNN :=
    { W1 := Matrix.of fun _ _ ↦ 0.01
      b1 := fun _ ↦ 0
      W2 := Matrix.of fun _ _ ↦ 0.01
      b2 := fun _ ↦ 0
      W3 := Matrix.of fun i _ ↦ (i.1 : ℝ) * 0.01
      b3 := fun _ ↦ 0 }
  refine ⟨M, key, net, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ?_⟩
    simp only [M]
    decide
  · intro a b hab
    have hval : ((2 * a.1 + 1 : ℕ) : ZMod 26).val = ((2 * b.1 + 1 : ℕ) : ZMod 26).val :=
      congrArg ZMod.val hab
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
    exact Fin.ext (by omega)
  · exact vigenereDecrypt_vigenereEncrypt (by omega) M key
  · refine babbage_kasiski_repetition (by omega) M key ?_ (by simp)
    rw [hasRepeatedNGram_iff]
    refine ⟨by decide, by decide, fun r ↦ ?_⟩
    simp only [M]
    congr 1
    omega
  · exact avgCosetIC_vigenereEncrypt_of_dvd (by omega) (dvd_refl 5) M key
  · exact twistIndex_vigenereEncrypt_of_dvd (by omega) (dvd_refl 5) M key
  · exact twistIndex_eq_100_of_gt_quot12 (by omega) (by omega) _
  · exact twistPlusPlusIndex_eq_zero_of_gt_quot12_succ (by omega) (by omega) _
  · exact fun c ↦ net.eval_pos _ c
  · exact net.eval_sum_eq_one _
  · exact predictedKeyLength_mem_Icc _

end Papers.arxiv_2312_09956
