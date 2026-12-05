module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Gretta, Eric Price, "Sharp Noisy
   Binary Search with Monotonic Probabilities", arXiv:2311.00840,
   https://arxiv.org/abs/2311.00840. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import CslibFrontier.Probability.PMF.Coin
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Topology.UnitInterval
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Sharp Noisy Binary Search with Monotonic Probabilities

Core mathematical carriers and definitions for Lucas Gretta and Eric Price,
*Sharp Noisy Binary Search with Monotonic Probabilities* (`arXiv:2311.00840`).

## Main definitions

* `Papers.arxiv_2311_00840.binEntropyBits`: base-2 binary entropy `H(p) = binEntropy p / log 2`.
* `Papers.arxiv_2311_00840.bacMutualInfo`, `bacZ`, `bacOptQ`, `bacCapacity`: mutual information,
  capacity-achieving input bias `q`, and channel capacity `C_{τ, ε}` of the `(τ, ε)`-binary
  asymmetric channel (Eqs. (1), (10)–(12)).
* `Papers.arxiv_2311_00840.dFactor`: Bayesian update multipliers `d_{x, y}` (Eqs. (4)–(7)).
* `Papers.arxiv_2311_00840.IsGoodInterval`: `(τ, ε)`-good intervals `[i, i+1]` (Definition, §1.1).
* `Papers.arxiv_2311_00840.MonotonicNBSInstance`, `fixedNoiseInstance`: `MonotonicNBS` and
  `FixedNoiseNBS` problem instances.
* `Papers.arxiv_2311_00840.QueryTree`, `RandQueryAlg`: deterministic and randomized adaptive
  noisy-coin query algorithms with exact query-count distributions.
* `Papers.arxiv_2311_00840.bacChannel`, `FeedbackCode`, `SharedRandFeedbackProtocol`: binary
  asymmetric channel and interactive feedback protocols with shared randomness (§5).
-/

public section

namespace Papers.arxiv_2311_00840

open scoped unitInterval ENNReal
open Cslib.Probability.PMF

/-! ### Binary entropy in bits and Binary Asymmetric Channel parameters -/

/-- Binary entropy in bits, `H(p) = -p log₂ p - (1 - p) log₂(1 - p)`. -/
@[expose] public noncomputable def binEntropyBits (p : ℝ) : ℝ :=
  Real.binEntropy p / Real.log 2

/-- Mutual information (in bits) of the `(τ, ε)`-binary asymmetric channel when sending the
`(τ + ε)`-coin with probability `q` and the `(τ - ε)`-coin with probability `1 - q`
(Eq. `eq:Ctaueps`). -/
@[expose] public noncomputable def bacMutualInfo (τ ε q : ℝ) : ℝ :=
  binEntropyBits ((1 - q) * (τ - ε) + q * (τ + ε)) -
    (1 - q) * binEntropyBits (τ - ε) - q * binEntropyBits (τ + ε)

/-- Auxiliary exponential ratio `z = 2^((H(τ - ε) - H(τ + ε)) / (2ε))` (Appendix A). -/
@[expose] public noncomputable def bacZ (τ ε : ℝ) : ℝ :=
  (2 : ℝ) ^ ((binEntropyBits (τ - ε) - binEntropyBits (τ + ε)) / (2 * ε))

/-- Capacity-achieving input probability `q` of the `(τ, ε)`-binary asymmetric channel
(Eq. `eq:qdef`). -/
@[expose] public noncomputable def bacOptQ (τ ε : ℝ) : ℝ :=
  ((1 - τ + ε) - 1 / (1 + bacZ τ ε)) / (2 * ε)

/-- Information capacity `C_{τ, ε}` of the `(τ, ε)`-binary asymmetric channel in bits
(Eq. `eq:cdef`). -/
@[expose] public noncomputable def bacCapacity (τ ε : ℝ) : ℝ :=
  Real.logb 2 (bacZ τ ε + 1) +
    (τ - ε) / (2 * ε) * binEntropyBits (τ + ε) -
    (τ + ε) / (2 * ε) * binEntropyBits (τ - ε)

/-- Bayesian update multiplier `d_{flip, isRight}` (Eqs. `eq:doo`–`eq:dll`):
`flip = false` corresponds to Tails (`0`), `flip = true` to Heads (`1`);
`isRight = false` corresponds to Left (`0`), `isRight = true` to Right (`1`). -/
@[expose] public noncomputable def dFactor (τ ε : ℝ) (flip isRight : Bool) : ℝ :=
  match flip, isRight with
  | false, false => (1 - τ - ε) / (1 - τ - (2 * bacOptQ τ ε - 1) * ε)
  | false, true => (1 - τ + ε) / (1 - τ - (2 * bacOptQ τ ε - 1) * ε)
  | true, false => (τ + ε) / (τ + (2 * bacOptQ τ ε - 1) * ε)
  | true, true => (τ - ε) / (τ + (2 * bacOptQ τ ε - 1) * ε)

@[simp]
theorem binEntropyBits_zero : binEntropyBits 0 = 0 := by
  simp [binEntropyBits]

@[simp]
theorem binEntropyBits_one : binEntropyBits 1 = 0 := by
  simp [binEntropyBits]

@[simp]
theorem binEntropyBits_two_inv : binEntropyBits 2⁻¹ = 1 := by
  have hlog : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  simp [binEntropyBits, Real.binEntropy_two_inv, hlog]

theorem binEntropyBits_half : binEntropyBits (1 / 2) = 1 := by
  rw [one_div, binEntropyBits_two_inv]

theorem binEntropyBits_one_sub (p : ℝ) : binEntropyBits (1 - p) = binEntropyBits p := by
  simp [binEntropyBits, Real.binEntropy_one_sub]

theorem binEntropyBits_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ binEntropyBits p :=
  div_nonneg (Real.binEntropy_nonneg hp0 hp1) (Real.log_pos one_lt_two).le

theorem binEntropyBits_le_one (p : ℝ) : binEntropyBits p ≤ 1 :=
  (div_le_one (Real.log_pos one_lt_two)).2 Real.binEntropy_le_log_two

theorem binEntropyBits_eq_neg_mul_logb {p : ℝ} :
    binEntropyBits p = -(p * Real.logb 2 p + (1 - p) * Real.logb 2 (1 - p)) := by
  rw [binEntropyBits, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,
    Real.negMulLog, Real.negMulLog, Real.logb, Real.logb]
  ring

theorem bacZ_pos (τ ε : ℝ) : 0 < bacZ τ ε :=
  Real.rpow_pos_of_pos two_pos _

@[simp]
theorem dFactor_false_false (τ ε : ℝ) :
    dFactor τ ε false false = (1 - τ - ε) / (1 - τ - (2 * bacOptQ τ ε - 1) * ε) := by rfl

@[simp]
theorem dFactor_false_true (τ ε : ℝ) :
    dFactor τ ε false true = (1 - τ + ε) / (1 - τ - (2 * bacOptQ τ ε - 1) * ε) := by rfl

@[simp]
theorem dFactor_true_false (τ ε : ℝ) :
    dFactor τ ε true false = (τ + ε) / (τ + (2 * bacOptQ τ ε - 1) * ε) := by rfl

@[simp]
theorem dFactor_true_true (τ ε : ℝ) :
    dFactor τ ε true true = (τ - ε) / (τ + (2 * bacOptQ τ ε - 1) * ε) := by rfl

/-- Relation between base-2 binary entropy `binEntropyBits` and natural-log `Real.binEntropy`. -/
theorem binEntropyBits_mul_log_two (p : ℝ) :
    binEntropyBits p * Real.log 2 = Real.binEntropy p := by
  rw [binEntropyBits, div_mul_cancel₀ _ (Real.log_pos one_lt_two).ne']

/-- Base-2 binary entropy `binEntropyBits` is concave on `[0, 1]`. -/
theorem binEntropyBits_concaveOn : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) binEntropyBits := by
  have h : binEntropyBits = fun p => (Real.log 2)⁻¹ * Real.binEntropy p := by
    funext p; rw [binEntropyBits, div_eq_inv_mul]
  rw [h]
  exact Real.strictConcave_binEntropy.concaveOn.smul (inv_nonneg.2 (Real.log_pos one_lt_two).le)

/-- Relationship between `bacMutualInfo` in bits and natural-log `Real.binEntropy`. -/
theorem bacMutualInfo_mul_log_two (τ ε q : ℝ) :
    bacMutualInfo τ ε q * Real.log 2 =
      Real.binEntropy ((1 - q) * (τ - ε) + q * (τ + ε)) -
        (1 - q) * Real.binEntropy (τ - ε) - q * Real.binEntropy (τ + ε) := by
  have hlog : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  simp only [bacMutualInfo, binEntropyBits]
  field_simp [hlog]

/-- Upper bound `bacMutualInfo τ ε q ≤ 1` for `q ∈ [0, 1]` and valid `(τ, ε)`. -/
theorem bacMutualInfo_le_one {τ ε q : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (hε0 : 0 ≤ ε)
    (hεl : ε < τ) (hεr : ε < 1 - τ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    bacMutualInfo τ ε q ≤ 1 := by
  rw [bacMutualInfo]
  have h1 : binEntropyBits ((1 - q) * (τ - ε) + q * (τ + ε)) ≤ 1 := binEntropyBits_le_one _
  have h2 : 0 ≤ binEntropyBits (τ - ε) := binEntropyBits_nonneg (by linarith) (by linarith)
  have h3 : 0 ≤ binEntropyBits (τ + ε) := binEntropyBits_nonneg (by linarith) (by linarith)
  nlinarith

/-- Fundamental identity `τ + (2q - 1)ε = 1 - 1 / (1 + z)`. -/
theorem tau_add_two_mul_bacOptQ_sub_one_mul_eps {τ ε : ℝ} (hε0 : 0 < ε) :
    τ + (2 * bacOptQ τ ε - 1) * ε = 1 - 1 / (1 + bacZ τ ε) := by
  have hne : ε ≠ 0 := hε0.ne'
  dsimp only [bacOptQ]
  field_simp [hne]
  ring

/-- Companion identity `τ + (2q - 1)ε = z / (1 + z)`. -/
theorem tau_add_two_mul_bacOptQ_sub_one_mul_eps_eq_div {τ ε : ℝ} (hε0 : 0 < ε) :
    τ + (2 * bacOptQ τ ε - 1) * ε = bacZ τ ε / (1 + bacZ τ ε) := by
  rw [tau_add_two_mul_bacOptQ_sub_one_mul_eps hε0]
  have hz : 0 < 1 + bacZ τ ε := by linarith [bacZ_pos τ ε]
  field_simp [hz.ne']
  ring

/-- Companion identity `1 - τ - (2q - 1)ε = 1 / (1 + z)`. -/
theorem one_sub_tau_sub_two_mul_bacOptQ_sub_one_mul_eps {τ ε : ℝ} (hε0 : 0 < ε) :
    1 - τ - (2 * bacOptQ τ ε - 1) * ε = 1 / (1 + bacZ τ ε) := by
  have h := tau_add_two_mul_bacOptQ_sub_one_mul_eps (τ := τ) hε0
  linarith

/-- Base-2 logarithm of `bacZ τ ε`. -/
theorem logb_bacZ {τ ε : ℝ} :
    Real.logb 2 (bacZ τ ε) = (binEntropyBits (τ - ε) - binEntropyBits (τ + ε)) / (2 * ε) := by
  rw [bacZ, Real.logb_rpow zero_lt_two one_lt_two.ne']

/-- Natural logarithm of `bacZ τ ε`. -/
theorem log_bacZ {τ ε : ℝ} :
    Real.log (bacZ τ ε) = (Real.binEntropy (τ - ε) - Real.binEntropy (τ + ε)) / (2 * ε) := by
  have h := logb_bacZ (τ := τ) (ε := ε)
  have hlog : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  rw [Real.logb, binEntropyBits, binEntropyBits] at h
  field_simp [hlog] at h ⊢
  linarith

/-- Lemma `lem:bayesgain` (first identity): `C_{τ, ε} = (τ+ε) lg d_{1,0} + (1-τ-ε) lg d_{0,0}`. -/
theorem bacCapacity_eq_kl_high {τ ε : ℝ} (hτ0 : 0 < τ) (hε0 : 0 < ε) (hεr : ε < 1 - τ) :
    bacCapacity τ ε =
      (τ + ε) * Real.logb 2 (dFactor τ ε true false) +
        (1 - τ - ε) * Real.logb 2 (dFactor τ ε false false) := by
  have hz : 0 < bacZ τ ε := bacZ_pos τ ε
  have hz1 : 0 < bacZ τ ε + 1 := by linarith
  have h1 : τ + (2 * bacOptQ τ ε - 1) * ε = bacZ τ ε / (bacZ τ ε + 1) := by
    rw [tau_add_two_mul_bacOptQ_sub_one_mul_eps_eq_div hε0, add_comm]
  have h2 : 1 - τ - (2 * bacOptQ τ ε - 1) * ε = 1 / (bacZ τ ε + 1) := by
    rw [one_sub_tau_sub_two_mul_bacOptQ_sub_one_mul_eps hε0, add_comm]
  have hp1 : 0 < τ + ε := by linarith
  have hp2 : 0 < 1 - τ - ε := by linarith
  have hd10 : dFactor τ ε true false = (τ + ε) * (bacZ τ ε + 1) / bacZ τ ε := by
    rw [dFactor_true_false, h1]; field_simp [hz.ne', hz1.ne']
  have hd00 : dFactor τ ε false false = (1 - τ - ε) * (bacZ τ ε + 1) := by
    rw [dFactor_false_false, h2]; field_simp [hz1.ne']
  rw [hd10, hd00, Real.logb_div (mul_pos hp1 hz1).ne' hz.ne',
    Real.logb_mul hp1.ne' hz1.ne', Real.logb_mul hp2.ne' hz1.ne', logb_bacZ]
  have hH : binEntropyBits (τ + ε) =
      -((τ + ε) * Real.logb 2 (τ + ε) + (1 - τ - ε) * Real.logb 2 (1 - τ - ε)) := by
    rw [binEntropyBits_eq_neg_mul_logb]; ring_nf
  rw [bacCapacity, hH]
  field_simp [hε0.ne']
  ring

/-- Lemma `lem:bayesgain` (second identity): `C_{τ, ε} = (τ-ε) lg d_{1,1} + (1-τ+ε) lg d_{0,1}`. -/
theorem bacCapacity_eq_kl_low {τ ε : ℝ} (hτ1 : τ < 1) (hε0 : 0 < ε) (hεl : ε < τ) :
    bacCapacity τ ε =
      (τ - ε) * Real.logb 2 (dFactor τ ε true true) +
        (1 - τ + ε) * Real.logb 2 (dFactor τ ε false true) := by
  have hz : 0 < bacZ τ ε := bacZ_pos τ ε
  have hz1 : 0 < bacZ τ ε + 1 := by linarith
  have h1 : τ + (2 * bacOptQ τ ε - 1) * ε = bacZ τ ε / (bacZ τ ε + 1) := by
    rw [tau_add_two_mul_bacOptQ_sub_one_mul_eps_eq_div hε0, add_comm]
  have h2 : 1 - τ - (2 * bacOptQ τ ε - 1) * ε = 1 / (bacZ τ ε + 1) := by
    rw [one_sub_tau_sub_two_mul_bacOptQ_sub_one_mul_eps hε0, add_comm]
  have hp1 : 0 < τ - ε := by linarith
  have hp2 : 0 < 1 - τ + ε := by linarith
  have hd11 : dFactor τ ε true true = (τ - ε) * (bacZ τ ε + 1) / bacZ τ ε := by
    rw [dFactor_true_true, h1]; field_simp [hz.ne', hz1.ne']
  have hd01 : dFactor τ ε false true = (1 - τ + ε) * (bacZ τ ε + 1) := by
    rw [dFactor_false_true, h2]; field_simp [hz1.ne']
  rw [hd11, hd01, Real.logb_div (mul_pos hp1 hz1).ne' hz.ne',
    Real.logb_mul hp1.ne' hz1.ne', Real.logb_mul hp2.ne' hz1.ne', logb_bacZ]
  have hH : binEntropyBits (τ - ε) =
      -((τ - ε) * Real.logb 2 (τ - ε) + (1 - τ + ε) * Real.logb 2 (1 - τ + ε)) := by
    rw [binEntropyBits_eq_neg_mul_logb]; ring_nf
  rw [bacCapacity, hH]
  field_simp [hε0.ne']
  ring

/-- Evaluating `bacMutualInfo` at `q = bacOptQ τ ε` yields `bacCapacity τ ε`. -/
theorem bacMutualInfo_eq_bacCapacity {τ ε : ℝ} (hε0 : 0 < ε) :
    bacMutualInfo τ ε (bacOptQ τ ε) = bacCapacity τ ε := by
  set q := bacOptQ τ ε
  have hbar : (1 - q) * (τ - ε) + q * (τ + ε) = τ + (2 * q - 1) * ε := by ring
  have h1 : τ + (2 * q - 1) * ε = bacZ τ ε / (bacZ τ ε + 1) := by
    rw [tau_add_two_mul_bacOptQ_sub_one_mul_eps_eq_div hε0, add_comm]
  have hz : 0 < bacZ τ ε := bacZ_pos τ ε
  have hz1 : 0 < bacZ τ ε + 1 := by linarith
  have hHbar : binEntropyBits (τ + (2 * q - 1) * ε) =
      Real.logb 2 (bacZ τ ε + 1) - (τ + (2 * q - 1) * ε) * Real.logb 2 (bacZ τ ε) := by
    rw [binEntropyBits_eq_neg_mul_logb, h1, show 1 - bacZ τ ε / (bacZ τ ε + 1) =
      1 / (bacZ τ ε + 1) by field_simp [hz1.ne']; ring]
    rw [Real.logb_div hz.ne' hz1.ne', Real.logb_div one_ne_zero hz1.ne', Real.logb_one]
    field_simp [hz1.ne']
    ring
  rw [bacMutualInfo, hbar, hHbar, logb_bacZ, bacCapacity]
  field_simp [hε0.ne']
  ring

/-- When `τ = 1 / 2`, `bacZ (1 / 2) ε = 1`. -/
theorem bacZ_half {ε : ℝ} : bacZ (1 / 2) ε = 1 := by
  have hsym : binEntropyBits (1 / 2 - ε) = binEntropyBits (1 / 2 + ε) := by
    rw [← binEntropyBits_one_sub]
    ring_nf
  rw [bacZ, hsym, sub_self, zero_div, Real.rpow_zero]

/-- When `τ = 1 / 2`, the optimal quantile is the median `q = 1 / 2`. -/
theorem bacOptQ_half {ε : ℝ} (hε0 : 0 < ε) : bacOptQ (1 / 2) ε = 1 / 2 := by
  rw [bacOptQ, bacZ_half]
  field_simp [hε0.ne']
  ring

/-- When `τ = 1 / 2`, `C_{1/2, ε} = 1 - H(1/2 - ε)`. -/
theorem bacCapacity_half {ε : ℝ} (hε0 : 0 < ε) :
    bacCapacity (1 / 2) ε = 1 - binEntropyBits (1 / 2 - ε) := by
  have hsym : binEntropyBits (1 / 2 + ε) = binEntropyBits (1 / 2 - ε) := by
    rw [← binEntropyBits_one_sub]
    ring_nf
  rw [bacCapacity, bacZ_half, hsym]
  have hlog : Real.logb 2 (1 + 1 : ℝ) = 1 := by norm_num
  rw [hlog]
  field_simp [hε0.ne']
  ring

/-- When `τ = 1 / 2`, `d_{0, 0} = 1 - 2ε`, `d_{0, 1} = 1 + 2ε`, `d_{1, 0} = 1 + 2ε`,
`d_{1, 1} = 1 - 2ε` (matching Algorithm 1). -/
theorem dFactor_half {ε : ℝ} (hε0 : 0 < ε) (flip isRight : Bool) :
    dFactor (1 / 2) ε flip isRight =
      if flip == isRight then 1 - 2 * ε else 1 + 2 * ε := by
  cases flip <;> cases isRight
  · rw [dFactor_false_false, bacOptQ_half hε0]; norm_num; ring
  · rw [dFactor_false_true, bacOptQ_half hε0]; norm_num; ring
  · rw [dFactor_true_false, bacOptQ_half hε0]; norm_num; ring
  · rw [dFactor_true_true, bacOptQ_half hε0]; norm_num; ring

/-! ### Monotonic Noisy Binary Search problem instances -/

/-- An interval `[i, i+1]` (0-indexed as `i : Fin (n - 1)`) is `(τ, ε)`-good if
`[p_i, p_{i+1}] ∩ (τ - ε, τ + ε)` is nonempty (Definition, §1.1). -/
public def IsGoodInterval {n : ℕ} (p : Fin n → I) (τ ε : ℝ) (i : Fin (n - 1)) : Prop :=
  (Set.Icc (p ⟨i.1, by omega⟩ : ℝ) (p ⟨i.1 + 1, by omega⟩) ∩
    Set.Ioo (τ - ε) (τ + ε)).Nonempty

/-- Characterization of `(τ, ε)`-good intervals for monotone coin probabilities when `0 < ε`. -/
theorem isGoodInterval_iff_of_mono {n : ℕ} {p : Fin n → I} (hmono : Monotone p)
    {τ ε : ℝ} (hε : 0 < ε) (i : Fin (n - 1)) :
    IsGoodInterval p τ ε i ↔
      (p ⟨i.1, by omega⟩ : ℝ) < τ + ε ∧ τ - ε < (p ⟨i.1 + 1, by omega⟩ : ℝ) := by
  constructor
  · rintro ⟨x, ⟨hxlo, hxhi⟩, ⟨hxgt, hxlt⟩⟩
    exact ⟨lt_of_le_of_lt hxlo hxlt, lt_of_lt_of_le hxgt hxhi⟩
  · rintro ⟨h1, h2⟩
    have hle : (p ⟨i.1, by omega⟩ : ℝ) ≤ (p ⟨i.1 + 1, by omega⟩ : ℝ) :=
      hmono (Fin.mk_le_mk.2 (Nat.le_succ i.1))
    set lo := max (p ⟨i.1, by omega⟩ : ℝ) (τ - ε) with hlo_def
    set hi := min (p ⟨i.1 + 1, by omega⟩ : ℝ) (τ + ε) with hhi_def
    by_cases hlt : lo < hi
    · refine ⟨(lo + hi) / 2, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · exact (le_max_left _ _).trans (show lo ≤ (lo + hi) / 2 by linarith)
      · exact (show (lo + hi) / 2 ≤ hi by linarith).trans (min_le_left _ _)
      · exact (le_max_right _ _).trans_lt (show lo < (lo + hi) / 2 by linarith)
      · exact (show (lo + hi) / 2 < hi by linarith).trans_le (min_le_right _ _)
    · have hle' : hi ≤ lo := not_lt.1 hlt
      have heq : (p ⟨i.1, by omega⟩ : ℝ) = (p ⟨i.1 + 1, by omega⟩ : ℝ) := by
        rw [hhi_def, hlo_def] at hle'
        rcases min_cases (p ⟨i.1 + 1, by omega⟩ : ℝ) (τ + ε) with ⟨hm, _⟩ | ⟨hm, _⟩ <;>
          rcases max_cases (p ⟨i.1, by omega⟩ : ℝ) (τ - ε) with ⟨hM, _⟩ | ⟨hM, _⟩ <;>
          linarith
      refine ⟨(p ⟨i.1, by omega⟩ : ℝ), ⟨le_rfl, heq.le⟩, ⟨?_, h1⟩⟩
      linarith

/-- Increasing `ε` enlarges the set of `(τ, ε)`-good intervals. -/
theorem IsGoodInterval.mono_eps {n : ℕ} {p : Fin n → I} {τ ε₁ ε₂ : ℝ} {i : Fin (n - 1)}
    (h : IsGoodInterval p τ ε₁ i) (hε : ε₁ ≤ ε₂) :
    IsGoodInterval p τ ε₂ i := by
  rcases h with ⟨x, hxIcc, hxgt, hxlt⟩
  exact ⟨x, hxIcc, by linarith, by linarith⟩

/-- An instance of `MonotonicNBS(τ, ε)` on `n ≥ 2` coins whose probabilities are nondecreasing
and straddle the target threshold `τ` (ensuring a crossing interval exists). -/
@[ext]
public structure MonotonicNBSInstance (n : ℕ) (τ : ℝ) where
  /-- At least two coins (so at least one interval exists). -/
  hn : 2 ≤ n
  /-- Heads probability of each coin. -/
  probs : Fin n → I
  /-- Coin probabilities are sorted in nondecreasing order. -/
  mono : Monotone probs
  /-- The first coin has bias at most `τ`. -/
  hlo : (probs ⟨0, by omega⟩ : ℝ) ≤ τ
  /-- The last coin has bias at least `τ`. -/
  hhi : τ ≤ (probs ⟨n - 1, by omega⟩ : ℝ)

/-- Construct the `FixedNoiseNBS` coin vector with threshold at interval `xStar : Fin (n - 1)`:
coins `≤ xStar` have bias `τ - ε` and coins `> xStar` have bias `τ + ε`. -/
public noncomputable def fixedNoiseProbs {n : ℕ} (τ ε : ℝ)
    (hτ0 : 0 < τ) (hτ1 : τ < 1) (hε0 : 0 < ε) (hε : ε ≤ min τ (1 - τ) / 2)
    (xStar : Fin (n - 1)) : Fin n → I :=
  fun i =>
    if i.1 ≤ xStar.1 then
      ⟨τ - ε, by
        have h1 : ε ≤ τ / 2 := hε.trans (div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two)
        constructor <;> linarith⟩
    else
      ⟨τ + ε, by
        have h2 : ε ≤ (1 - τ) / 2 :=
          hε.trans (div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two)
        constructor <;> linarith⟩

theorem fixedNoiseProbs_of_le {n : ℕ} {τ ε : ℝ}
    (hτ0 : 0 < τ) (hτ1 : τ < 1) (hε0 : 0 < ε) (hε : ε ≤ min τ (1 - τ) / 2)
    (xStar : Fin (n - 1)) {i : Fin n} (hi : i.1 ≤ xStar.1) :
    (fixedNoiseProbs τ ε hτ0 hτ1 hε0 hε xStar i : ℝ) = τ - ε := by
  simp [fixedNoiseProbs, hi]

theorem fixedNoiseProbs_of_gt {n : ℕ} {τ ε : ℝ}
    (hτ0 : 0 < τ) (hτ1 : τ < 1) (hε0 : 0 < ε) (hε : ε ≤ min τ (1 - τ) / 2)
    (xStar : Fin (n - 1)) {i : Fin n} (hi : xStar.1 < i.1) :
    (fixedNoiseProbs τ ε hτ0 hτ1 hε0 hε xStar i : ℝ) = τ + ε := by
  have hnot : ¬ (i.1 ≤ xStar.1) := by omega
  simp [fixedNoiseProbs, hnot]

/-- The `FixedNoiseNBS` instance with transition at interval `xStar : Fin (n - 1)`. -/
public noncomputable def fixedNoiseInstance {n : ℕ} (hn : 2 ≤ n) (τ ε : ℝ)
    (hτ0 : 0 < τ) (hτ1 : τ < 1) (hε0 : 0 < ε) (hε : ε ≤ min τ (1 - τ) / 2)
    (xStar : Fin (n - 1)) : MonotonicNBSInstance n τ where
  hn := hn
  probs := fixedNoiseProbs τ ε hτ0 hτ1 hε0 hε xStar
  mono := by
    intro i j hij
    change ((fixedNoiseProbs τ ε hτ0 hτ1 hε0 hε xStar i : I) : ℝ) ≤
      ((fixedNoiseProbs τ ε hτ0 hτ1 hε0 hε xStar j : I) : ℝ)
    dsimp [fixedNoiseProbs]
    split_ifs with h1 h2 h2
    · exact le_rfl
    · linarith
    · omega
    · exact le_rfl
  hlo := by
    have h0 : ((fixedNoiseProbs τ ε hτ0 hτ1 hε0 hε xStar ⟨0, by omega⟩ : I) : ℝ) = τ - ε := by
      simp [fixedNoiseProbs]
    rw [h0]
    linarith
  hhi := by
    have h1 : ((fixedNoiseProbs τ ε hτ0 hτ1 hε0 hε xStar ⟨n - 1, by omega⟩ : I) : ℝ) = τ + ε := by
      have hnot : ¬ (n - 1 ≤ xStar.1) := by omega
      simp [fixedNoiseProbs, hnot]
    rw [h1]
    linarith

theorem fixedNoiseInstance_probs {n : ℕ} (hn : 2 ≤ n) (τ ε : ℝ)
    (hτ0 : 0 < τ) (hτ1 : τ < 1) (hε0 : 0 < ε) (hε : ε ≤ min τ (1 - τ) / 2)
    (xStar : Fin (n - 1)) :
    (fixedNoiseInstance hn τ ε hτ0 hτ1 hε0 hε xStar).probs =
      fixedNoiseProbs τ ε hτ0 hτ1 hε0 hε xStar := by rfl

/-- On a `FixedNoiseNBS` instance with threshold `xStar`, `xStar` is the unique `(τ, ε)`-good
interval. -/
theorem isGoodInterval_fixedNoiseProbs_iff {n : ℕ} {τ ε : ℝ}
    (hτ0 : 0 < τ) (hτ1 : τ < 1) (hε0 : 0 < ε) (hε : ε ≤ min τ (1 - τ) / 2)
    (xStar i : Fin (n - 1)) :
    IsGoodInterval (fixedNoiseProbs τ ε hτ0 hτ1 hε0 hε xStar) τ ε i ↔ i = xStar := by
  have hn : 2 ≤ n := by have := i.2; omega
  have hmono : Monotone (fixedNoiseProbs τ ε hτ0 hτ1 hε0 hε xStar) :=
    (fixedNoiseInstance hn τ ε hτ0 hτ1 hε0 hε xStar).mono
  rw [isGoodInterval_iff_of_mono hmono hε0]
  dsimp [fixedNoiseProbs]
  constructor
  · rintro ⟨h1, h2⟩
    ext
    split_ifs at h1 h2 <;> linarith
  · rintro rfl
    have hle : i.1 ≤ i.1 := le_rfl
    have hnot : ¬ (i.1 + 1 ≤ i.1) := by omega
    simp only [hle, hnot, ↓reduceIte]
    constructor <;> linarith

/-- Sub-instance obtained by restricting `inst` to a strictly increasing list of coin indices
whose endpoints are `0` and `n - 1`. -/
public def MonotonicNBSInstance.restrict {n m : ℕ} {τ : ℝ} (inst : MonotonicNBSInstance n τ)
    (hm : 2 ≤ m) (idx : Fin m → Fin n) (hmono : Monotone idx)
    (hfirst : idx ⟨0, by omega⟩ = ⟨0, by have := inst.hn; omega⟩)
    (hlast : idx ⟨m - 1, by omega⟩ = ⟨n - 1, by have := inst.hn; omega⟩) :
    MonotonicNBSInstance m τ where
  hn := hm
  probs := fun j => inst.probs (idx j)
  mono := inst.mono.comp hmono
  hlo := by
    change (inst.probs (idx ⟨0, by omega⟩) : ℝ) ≤ τ
    rw [hfirst]
    exact inst.hlo
  hhi := by
    change τ ≤ (inst.probs (idx ⟨m - 1, by omega⟩) : ℝ)
    rw [hlast]
    exact inst.hhi

theorem MonotonicNBSInstance.restrict_probs {n m : ℕ} {τ : ℝ} (inst : MonotonicNBSInstance n τ)
    (hm : 2 ≤ m) (idx : Fin m → Fin n) (hmono : Monotone idx)
    (hfirst : idx ⟨0, by omega⟩ = ⟨0, by have := inst.hn; omega⟩)
    (hlast : idx ⟨m - 1, by omega⟩ = ⟨n - 1, by have := inst.hn; omega⟩) :
    (inst.restrict hm idx hmono hfirst hlast).probs = inst.probs ∘ idx := by rfl

/-- Existence of the canonical crossing interval `a = max {i < n - 1 | p_i ≤ τ}` for any
`MonotonicNBSInstance`, satisfying `p_a ≤ τ ≤ p_{a+1}`. -/
theorem MonotonicNBSInstance.exists_crossing {n : ℕ} {τ : ℝ} (inst : MonotonicNBSInstance n τ) :
    ∃ a : Fin (n - 1), (inst.probs ⟨a.1, by omega⟩ : ℝ) ≤ τ ∧
      τ ≤ (inst.probs ⟨a.1 + 1, by omega⟩ : ℝ) := by
  classical
  have hn := inst.hn
  let S : Finset (Fin (n - 1)) :=
    Finset.univ.filter fun i => (inst.probs ⟨i.1, by omega⟩ : ℝ) ≤ τ
  have hS : S.Nonempty := by
    refine ⟨⟨0, by omega⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, inst.hlo⟩⟩
  let a := S.max' hS
  have haS : a ∈ S := Finset.max'_mem S hS
  have halo : (inst.probs ⟨a.1, by omega⟩ : ℝ) ≤ τ := (Finset.mem_filter.1 haS).2
  refine ⟨a, halo, ?_⟩
  by_cases htop : a.1 + 1 = n - 1
  · have hEq : (⟨a.1 + 1, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ := Fin.ext htop
    rw [hEq]
    exact inst.hhi
  · by_contra hlt
    push Not at hlt
    let a' : Fin (n - 1) := ⟨a.1 + 1, by omega⟩
    have ha'S : a' ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt.le⟩
    have hle := Finset.le_max' S a' ha'S
    change a.1 + 1 ≤ a.1 at hle
    omega

/-! ### Adaptive noisy-coin query trees and randomized query algorithms -/

/-- A deterministic adaptive noisy-coin query tree over `n` coins returning a value in `α`.
Each internal node flips a coin `c : Fin n` and branches on Tails (`false`) or Heads (`true`). -/
public inductive QueryTree (n : ℕ) (α : Type*) : Type _
  | /-- Terminate immediately with output `out`, making `0` queries. -/
    done (out : α) : QueryTree n α
  | /-- Query `coin`, continuing with `onTails` on `false` and `onHeads` on `true`. -/
    query (coin : Fin n) (onTails onHeads : QueryTree n α) : QueryTree n α

namespace QueryTree

variable {n : ℕ} {α β : Type*}

/-- Worst-case number of coin queries made by a query tree. -/
public def depth : QueryTree n α → ℕ
  | .done _ => 0
  | .query _ f0 f1 => 1 + max f0.depth f1.depth

/-- Map a post-processing function over the output of a query tree. -/
public def map (g : α → β) : QueryTree n α → QueryTree n β
  | .done a => .done (g a)
  | .query c f0 f1 => .query c (f0.map g) (f1.map g)

/-- Sequential adaptive composition of query trees. -/
public def bind : QueryTree n α → (α → QueryTree n β) → QueryTree n β
  | .done a, k => k a
  | .query c f0 f1, k => .query c (f0.bind k) (f1.bind k)

/-- Reindex coin queries along `idx : Fin m → Fin n` (embedding a subproblem query tree into a
larger problem). -/
public def reindex {m : ℕ} (idx : Fin m → Fin n) : QueryTree m α → QueryTree n α
  | .done a => .done a
  | .query c f0 f1 => .query (idx c) (f0.reindex idx) (f1.reindex idx)

/-- Truncate a query tree to make at most `m` queries, returning `default` if depth `m` is
exceeded. -/
public def truncate (default : α) : ℕ → QueryTree n α → QueryTree n α
  | _, .done a => .done a
  | 0, .query _ _ _ => .done default
  | m + 1, .query c f0 f1 => .query c (f0.truncate default m) (f1.truncate default m)

/-- Execute a deterministic query tree against coin biases `p`, returning the joint distribution
of `(output, queriesUsed)`. -/
public noncomputable def runWithCount (p : Fin n → I) : QueryTree n α → PMF (α × ℕ)
  | .done a => PMF.pure (a, 0)
  | .query c f0 f1 =>
      (coin (p c)).bind fun b =>
        (if b then f1.runWithCount p else f0.runWithCount p).map fun z => (z.1, z.2 + 1)

/-- Output distribution of a deterministic query tree against coin biases `p`. -/
public noncomputable def run (p : Fin n → I) (t : QueryTree n α) : PMF α :=
  (t.runWithCount p).map Prod.fst

@[simp]
theorem depth_done (a : α) : (QueryTree.done (n := n) a).depth = 0 := by rfl

@[simp]
theorem depth_query (c : Fin n) (f0 f1 : QueryTree n α) :
    (QueryTree.query c f0 f1).depth = 1 + max f0.depth f1.depth := by rfl

@[simp]
theorem depth_map (g : α → β) : ∀ t : QueryTree n α, (t.map g).depth = t.depth
  | .done _ => by rfl
  | .query _ f0 f1 => by simp [map, depth_map g f0, depth_map g f1]

@[simp]
theorem depth_reindex {m : ℕ} (idx : Fin m → Fin n) :
    ∀ t : QueryTree m α, (t.reindex idx).depth = t.depth
  | .done _ => by rfl
  | .query _ f0 f1 => by simp [reindex, depth_reindex idx f0, depth_reindex idx f1]

theorem depth_bind_le (t : QueryTree n α) (k : α → QueryTree n β) {B : ℕ}
    (hk : ∀ a, (k a).depth ≤ B) :
    (t.bind k).depth ≤ t.depth + B := by
  induction t with
  | done a => simpa [bind] using hk a
  | query c f0 f1 ih0 ih1 =>
    simp only [bind, depth]
    omega

theorem depth_truncate_le (default : α) : ∀ (m : ℕ) (t : QueryTree n α),
    (t.truncate default m).depth ≤ m
  | _, .done _ => by simp [truncate]
  | 0, .query _ _ _ => by simp [truncate]
  | m + 1, .query _ f0 f1 => by
    simp only [truncate, depth]
    have h0 := depth_truncate_le default m f0
    have h1 := depth_truncate_le default m f1
    omega

@[simp]
theorem runWithCount_done (p : Fin n → I) (a : α) :
    (QueryTree.done a).runWithCount p = PMF.pure (a, 0) := by rfl

theorem runWithCount_query (p : Fin n → I) (c : Fin n) (f0 f1 : QueryTree n α) :
    (QueryTree.query c f0 f1).runWithCount p =
      (coin (p c)).bind fun b =>
        (if b then f1.runWithCount p else f0.runWithCount p).map fun z => (z.1, z.2 + 1) := by rfl

theorem runWithCount_map (p : Fin n → I) (g : α → β) :
    ∀ t : QueryTree n α,
      (t.map g).runWithCount p = (t.runWithCount p).map (Prod.map g id)
  | .done a => by simp [map, runWithCount]
  | .query c f0 f1 => by
    simp only [map, runWithCount, PMF.map_bind, PMF.map_comp]
    congr 1
    funext b
    cases b <;> simp [runWithCount_map p g, PMF.map_comp, Function.comp_def]

theorem runWithCount_reindex {m : ℕ} (p : Fin n → I) (idx : Fin m → Fin n) :
    ∀ t : QueryTree m α,
      (t.reindex idx).runWithCount p = t.runWithCount (p ∘ idx)
  | .done _ => by rfl
  | .query c f0 f1 => by
    simp only [reindex, runWithCount, Function.comp_apply]
    congr 1
    funext b
    cases b <;> simp [runWithCount_reindex p idx]

theorem runWithCount_bind (p : Fin n → I) (t : QueryTree n α) (k : α → QueryTree n β) :
    (t.bind k).runWithCount p =
      (t.runWithCount p).bind fun z =>
        ((k z.1).runWithCount p).map fun w => (w.1, z.2 + w.2) := by
  induction t with
  | done a =>
    simp only [bind, runWithCount, PMF.pure_bind, zero_add]
    exact (PMF.map_id ((k a).runWithCount p)).symm
  | query c f0 f1 ih0 ih1 =>
    simp only [bind, runWithCount, PMF.bind_bind, PMF.bind_map]
    congr 1
    funext b
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, ih0, PMF.map_bind, PMF.map_comp]
      congr 1
      funext z
      congr 1
      funext w
      simp [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
    · simp only [↓reduceIte, ih1, PMF.map_bind, PMF.map_comp]
      congr 1
      funext z
      congr 1
      funext w
      simp [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

theorem run_eq_map_fst (p : Fin n → I) (t : QueryTree n α) :
    t.run p = (t.runWithCount p).map Prod.fst := by rfl

@[simp]
theorem run_done (p : Fin n → I) (a : α) : (QueryTree.done a).run p = PMF.pure a := by
  simp [run, runWithCount]

theorem run_query (p : Fin n → I) (c : Fin n) (f0 f1 : QueryTree n α) :
    (QueryTree.query c f0 f1).run p =
      (coin (p c)).bind fun b => if b then f1.run p else f0.run p := by
  simp only [run, runWithCount, PMF.map_bind]
  congr 1
  funext b
  cases b <;> simp [PMF.map_comp, Function.comp_def]

theorem run_bind (p : Fin n → I) (t : QueryTree n α) (k : α → QueryTree n β) :
    (t.bind k).run p = (t.run p).bind fun a => (k a).run p := by
  simp only [run, runWithCount_bind, PMF.map_bind, PMF.bind_map, PMF.map_comp]
  rfl

/-- Every execution of a query tree uses at most `t.depth` queries. -/
theorem mem_support_runWithCount_snd_le_depth (p : Fin n → I) :
    ∀ (t : QueryTree n α) {z : α × ℕ}, z ∈ (t.runWithCount p).support → z.2 ≤ t.depth
  | .done a, z, hz => by
    rw [runWithCount_done, PMF.support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact le_rfl
  | .query c f0 f1, z, hz => by
    rw [runWithCount_query, PMF.mem_support_bind_iff] at hz
    rcases hz with ⟨b, _, hb⟩
    rw [PMF.mem_support_map_iff] at hb
    rcases hb with ⟨w, hw, rfl⟩
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte] at hw
      have h := mem_support_runWithCount_snd_le_depth p f0 hw
      simp only [depth]
      omega
    · simp only [↓reduceIte] at hw
      have h := mem_support_runWithCount_snd_le_depth p f1 hw
      simp only [depth]
      omega

/-- The execution distribution of any query tree has finite support. -/
theorem support_runWithCount_finite (p : Fin n → I) :
    ∀ t : QueryTree n α, (t.runWithCount p).support.Finite
  | .done a => by simp [runWithCount_done]
  | .query c f0 f1 => by
    have h0 := (support_runWithCount_finite p f0).image (fun z : α × ℕ => (z.1, z.2 + 1))
    have h1 := (support_runWithCount_finite p f1).image (fun z : α × ℕ => (z.1, z.2 + 1))
    refine (h0.union h1).subset ?_
    intro z hz
    rw [runWithCount_query, PMF.mem_support_bind_iff] at hz
    rcases hz with ⟨b, _, hb⟩
    rw [PMF.mem_support_map_iff] at hb
    rcases hb with ⟨w, hw, rfl⟩
    cases b
    · left; exact ⟨w, hw, rfl⟩
    · right; exact ⟨w, hw, rfl⟩

/-- Truncation preserves the exact probability of every outcome completing in `≤ m` queries. -/
theorem toOuterMeasure_runWithCount_truncate_ge (p : Fin n → I) (default : α)
    (P : α → Prop) :
    ∀ (m : ℕ) (t : QueryTree n α),
      (t.runWithCount p).toOuterMeasure {z | P z.1 ∧ z.2 ≤ m} ≤
        ((t.truncate default m).runWithCount p).toOuterMeasure {z | P z.1}
  | m, .done a => by
    simp only [truncate, runWithCount_done]
    exact MeasureTheory.measure_mono fun z hz => hz.1
  | 0, .query c f0 f1 => by
    have hzero : ((QueryTree.query c f0 f1).runWithCount p).toOuterMeasure
        {z | P z.1 ∧ z.2 ≤ 0} = 0 := by
      rw [PMF.toOuterMeasure_apply, tsum_eq_zero_iff]
      intro z
      by_cases hz : z ∈ ({z : α × ℕ | P z.1 ∧ z.2 ≤ 0})
      · rw [Set.indicator_of_mem hz, PMF.apply_eq_zero_iff]
        intro hmem
        rw [runWithCount_query, PMF.mem_support_bind_iff] at hmem
        rcases hmem with ⟨b, _, hb⟩
        rw [PMF.mem_support_map_iff] at hb
        rcases hb with ⟨w, _, rfl⟩
        exact absurd hz.2 (by omega)
      · rw [Set.indicator_of_notMem hz]
    rw [hzero]
    exact bot_le
  | m + 1, .query c f0 f1 => by
    simp only [truncate, runWithCount_query, PMF.toOuterMeasure_bind_apply]
    refine tsum_le_tsum fun b => mul_le_mul_right ?_ _
    rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply]
    have hpre : ((fun z : α × ℕ => (z.1, z.2 + 1)) ⁻¹' {z | P z.1 ∧ z.2 ≤ m + 1}) =
        {z : α × ℕ | P z.1 ∧ z.2 ≤ m} := by
      ext ⟨a, k⟩
      simp
    have hpre2 : ((fun z : α × ℕ => (z.1, z.2 + 1)) ⁻¹' {z | P z.1}) =
        {z : α × ℕ | P z.1} := rfl
    rw [hpre, hpre2]
    cases b
    · exact toOuterMeasure_runWithCount_truncate_ge p default P m f0
    · exact toOuterMeasure_runWithCount_truncate_ge p default P m f1

end QueryTree

/-- A randomized adaptive noisy-coin query algorithm over `n` coins returning a value in `α`,
modeled as a finitely supported distribution over deterministic adaptive query trees. -/
@[ext]
public structure RandQueryAlg (n : ℕ) (α : Type*) where
  /-- Distribution over deterministic adaptive query trees. -/
  dist : PMF (QueryTree n α)
  /-- Finiteness of the random-seed support. -/
  finite_support : dist.support.Finite

namespace RandQueryAlg

variable {n : ℕ} {α : Type*}

/-- Embed a deterministic query tree as a randomized query algorithm. -/
public noncomputable def ofTree (t : QueryTree n α) : RandQueryAlg n α where
  dist := PMF.pure t
  finite_support := by simp

/-- Random mixture: with probability `q` run `A`, and with probability `1 - q` run `B`. -/
public noncomputable def mix (q : I) (A B : RandQueryAlg n α) : RandQueryAlg n α where
  dist := (coin q).bind fun b => if b then A.dist else B.dist
  finite_support := by
    refine (A.finite_support.union B.finite_support).subset ?_
    intro t ht
    rw [PMF.mem_support_bind_iff] at ht
    rcases ht with ⟨b, _, hb⟩
    cases b
    · right; simpa using hb
    · left; simpa using hb

/-- Zero-query algorithm that outputs a uniformly random index in `Fin m` (`0 < m`). -/
public noncomputable def uniformDone {m : ℕ} [NeZero m] : RandQueryAlg n (Fin m) where
  dist := (uniformOfFintype (Fin m)).map QueryTree.done
  finite_support := (Set.finite_univ.image QueryTree.done).subset fun t ht => by
    rw [PMF.mem_support_map_iff] at ht
    rcases ht with ⟨x, _, rfl⟩
    exact ⟨x, Set.mem_univ x, rfl⟩

/-- Truncate every tree in a randomized algorithm to depth at most `m`. -/
public noncomputable def truncate (default : α) (m : ℕ) (A : RandQueryAlg n α) :
    RandQueryAlg n α where
  dist := A.dist.map (QueryTree.truncate default m)
  finite_support := (A.finite_support.image (QueryTree.truncate default m)).subset fun t ht => by
    rw [PMF.mem_support_map_iff] at ht
    rcases ht with ⟨t0, ht0, rfl⟩
    exact ⟨t0, ht0, rfl⟩

/-- Joint distribution of `(output, queriesUsed)` when executing `A` on coin biases `p`. -/
public noncomputable def runWithCount (A : RandQueryAlg n α) (p : Fin n → I) : PMF (α × ℕ) :=
  A.dist.bind fun t => t.runWithCount p

/-- Output distribution when executing `A` on coin biases `p`. -/
public noncomputable def run (A : RandQueryAlg n α) (p : Fin n → I) : PMF α :=
  (A.runWithCount p).map Prod.fst

/-- Probability that `A` outputs a `(τ, ε)`-good interval on coin biases `p`. -/
public noncomputable def successProb (A : RandQueryAlg n (Fin (n - 1))) (p : Fin n → I)
    (τ ε : ℝ) : ℝ :=
  ((A.runWithCount p).toOuterMeasure {z | IsGoodInterval p τ ε z.1}).toReal

/-- Expected number of coin queries used by `A` on coin biases `p`. -/
public noncomputable def expectedQueries (A : RandQueryAlg n α) (p : Fin n → I) : ℝ :=
  ∑' z, ((A.runWithCount p) z).toReal * (z.2 : ℝ)

/-- Probability that `A` makes at least `bound` queries on coin biases `p`. -/
public noncomputable def probQueriesGe (A : RandQueryAlg n α) (p : Fin n → I) (bound : ℝ) : ℝ :=
  ((A.runWithCount p).toOuterMeasure {z | bound ≤ (z.2 : ℝ)}).toReal

/-- Maximum query depth across all trees in the support of `A`. -/
public noncomputable def maxDepth (A : RandQueryAlg n α) : ℕ :=
  A.finite_support.toFinset.sup QueryTree.depth

theorem runWithCount_eq (A : RandQueryAlg n α) (p : Fin n → I) :
    A.runWithCount p = A.dist.bind fun t => t.runWithCount p := by rfl

theorem run_eq (A : RandQueryAlg n α) (p : Fin n → I) :
    A.run p = (A.runWithCount p).map Prod.fst := by rfl

theorem run_eq_bind (A : RandQueryAlg n α) (p : Fin n → I) :
    A.run p = A.dist.bind fun t => t.run p := by
  simp only [run, runWithCount, QueryTree.run, PMF.map_bind]

theorem successProb_eq (A : RandQueryAlg n (Fin (n - 1))) (p : Fin n → I) (τ ε : ℝ) :
    A.successProb p τ ε =
      ((A.runWithCount p).toOuterMeasure {z | IsGoodInterval p τ ε z.1}).toReal := by rfl

theorem expectedQueries_eq (A : RandQueryAlg n α) (p : Fin n → I) :
    A.expectedQueries p = ∑' z, ((A.runWithCount p) z).toReal * (z.2 : ℝ) := by rfl

theorem probQueriesGe_eq (A : RandQueryAlg n α) (p : Fin n → I) (bound : ℝ) :
    A.probQueriesGe p bound =
      ((A.runWithCount p).toOuterMeasure {z | bound ≤ (z.2 : ℝ)}).toReal := by rfl

theorem successProb_nonneg (A : RandQueryAlg n (Fin (n - 1))) (p : Fin n → I) (τ ε : ℝ) :
    0 ≤ A.successProb p τ ε := ENNReal.toReal_nonneg

theorem successProb_le_one (A : RandQueryAlg n (Fin (n - 1))) (p : Fin n → I) (τ ε : ℝ) :
    A.successProb p τ ε ≤ 1 := by
  rw [successProb]
  have hle : (A.runWithCount p).toOuterMeasure {z | IsGoodInterval p τ ε z.1} ≤ 1 := by
    have h1 := MeasureTheory.measure_mono (μ := (A.runWithCount p).toOuterMeasure)
      (Set.subset_univ {z : Fin (n - 1) × ℕ | IsGoodInterval p τ ε z.1})
    have huniv : (A.runWithCount p).toOuterMeasure Set.univ = 1 := by
      rw [PMF.toOuterMeasure_apply]; simp [PMF.tsum_coe]
    exact h1.trans_eq huniv
  exact (ENNReal.toReal_mono ENNReal.one_ne_top hle).trans_eq ENNReal.toReal_one

theorem expectedQueries_nonneg (A : RandQueryAlg n α) (p : Fin n → I) :
    0 ≤ A.expectedQueries p :=
  tsum_nonneg fun _ => mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _)

theorem probQueriesGe_le_one (A : RandQueryAlg n α) (p : Fin n → I) (bound : ℝ) :
    A.probQueriesGe p bound ≤ 1 := by
  rw [probQueriesGe]
  have hle : (A.runWithCount p).toOuterMeasure {z | bound ≤ (z.2 : ℝ)} ≤ 1 := by
    have h1 := MeasureTheory.measure_mono (μ := (A.runWithCount p).toOuterMeasure)
      (Set.subset_univ {z : α × ℕ | bound ≤ (z.2 : ℝ)})
    have huniv : (A.runWithCount p).toOuterMeasure Set.univ = 1 := by
      rw [PMF.toOuterMeasure_apply]; simp [PMF.tsum_coe]
    exact h1.trans_eq huniv
  exact (ENNReal.toReal_mono ENNReal.one_ne_top hle).trans_eq ENNReal.toReal_one

theorem maxDepth_le (A : RandQueryAlg n α) {m : ℕ}
    (h : ∀ t ∈ A.dist.support, t.depth ≤ m) : A.maxDepth ≤ m := by
  classical
  refine Finset.sup_le fun t ht => h t (A.finite_support.mem_toFinset.1 ht)

theorem depth_le_maxDepth (A : RandQueryAlg n α) {t : QueryTree n α} (ht : t ∈ A.dist.support) :
    t.depth ≤ A.maxDepth :=
  Finset.le_sup (f := QueryTree.depth) (A.finite_support.mem_toFinset.2 ht)

theorem support_runWithCount_finite (A : RandQueryAlg n α) (p : Fin n → I) :
    (A.runWithCount p).support.Finite := by
  have h : (A.runWithCount p).support ⊆ ⋃ t ∈ A.dist.support, (t.runWithCount p).support := by
    intro z hz
    rw [runWithCount, PMF.mem_support_bind_iff] at hz
    rcases hz with ⟨t, ht, hzt⟩
    exact Set.mem_biUnion ht hzt
  exact (A.finite_support.biUnion fun t _ => t.support_runWithCount_finite p).subset h

theorem mem_support_runWithCount_snd_le_maxDepth (A : RandQueryAlg n α) (p : Fin n → I)
    {z : α × ℕ} (hz : z ∈ (A.runWithCount p).support) : z.2 ≤ A.maxDepth := by
  rw [runWithCount, PMF.mem_support_bind_iff] at hz
  rcases hz with ⟨t, ht, hzt⟩
  exact (t.mem_support_runWithCount_snd_le_depth p hzt).trans (A.depth_le_maxDepth ht)

theorem maxDepth_ofTree (t : QueryTree n α) : (ofTree t).maxDepth = t.depth := by
  classical
  simp [maxDepth, ofTree]

theorem maxDepth_truncate_le (default : α) (m : ℕ) (A : RandQueryAlg n α) :
    (A.truncate default m).maxDepth ≤ m := by
  classical
  refine Finset.sup_le fun t ht => ?_
  rw [Set.Finite.mem_toFinset] at ht
  rw [truncate, PMF.mem_support_map_iff] at ht
  rcases ht with ⟨t0, _, rfl⟩
  exact QueryTree.depth_truncate_le default m t0

@[simp]
theorem runWithCount_ofTree (t : QueryTree n α) (p : Fin n → I) :
    (ofTree t).runWithCount p = t.runWithCount p := by
  simp [ofTree, runWithCount]

theorem runWithCount_mix (q : I) (A B : RandQueryAlg n α) (p : Fin n → I) :
    (mix q A B).runWithCount p =
      (coin q).bind fun b => if b then A.runWithCount p else B.runWithCount p := by
  simp only [mix, runWithCount, PMF.bind_bind]
  congr 1
  funext b
  cases b <;> rfl

theorem toOuterMeasure_runWithCount_mix (q : I) (A B : RandQueryAlg n α) (p : Fin n → I)
    (E : Set (α × ℕ)) :
    (((mix q A B).runWithCount p).toOuterMeasure E).toReal =
      (q : ℝ) * ((A.runWithCount p).toOuterMeasure E).toReal +
        (1 - (q : ℝ)) * ((B.runWithCount p).toOuterMeasure E).toReal := by
  rw [runWithCount_mix, toOuterMeasure_bind_toReal, Fintype.sum_bool]
  simp only [coin_apply_toReal, ↓reduceIte, Bool.false_eq_true]

theorem successProb_mix (q : I) (A B : RandQueryAlg n (Fin (n - 1))) (p : Fin n → I) (τ ε : ℝ) :
    (mix q A B).successProb p τ ε =
      (q : ℝ) * A.successProb p τ ε + (1 - (q : ℝ)) * B.successProb p τ ε :=
  toOuterMeasure_runWithCount_mix q A B p _

theorem probQueriesGe_mix (q : I) (A B : RandQueryAlg n α) (p : Fin n → I) (bound : ℝ) :
    (mix q A B).probQueriesGe p bound =
      (q : ℝ) * A.probQueriesGe p bound + (1 - (q : ℝ)) * B.probQueriesGe p bound :=
  toOuterMeasure_runWithCount_mix q A B p _

theorem expectedQueries_le_maxDepth (A : RandQueryAlg n α) (p : Fin n → I) :
    A.expectedQueries p ≤ (A.maxDepth : ℝ) := by
  classical
  let S := (A.support_runWithCount_finite p).toFinset
  have hsum : A.expectedQueries p = ∑ z ∈ S, ((A.runWithCount p) z).toReal * (z.2 : ℝ) := by
    rw [expectedQueries]
    refine tsum_eq_sum fun z hz => ?_
    have hz' : z ∉ (A.runWithCount p).support := by
      simpa [S, Set.Finite.mem_toFinset] using hz
    rw [((A.runWithCount p).apply_eq_zero_iff z).2 hz', ENNReal.toReal_zero, zero_mul]
  have hmass : ∑ z ∈ S, ((A.runWithCount p) z).toReal = 1 := by
    have h1 : ∑' z, ((A.runWithCount p) z).toReal = 1 := by
      have hts := (A.runWithCount p).tsum_coe
      have hne : ∀ z, (A.runWithCount p) z ≠ ⊤ := fun z => PMF.apply_ne_top _ z
      have hsumm : Summable fun z => ((A.runWithCount p) z).toReal := by
        refine summable_of_ne_finset_zero (s := S) fun z hz => ?_
        have hz' : z ∉ (A.runWithCount p).support := by
          simpa [S, Set.Finite.mem_toFinset] using hz
        rw [((A.runWithCount p).apply_eq_zero_iff z).2 hz', ENNReal.toReal_zero]
      have hconv : ENNReal.ofReal (∑' z, ((A.runWithCount p) z).toReal) =
          ∑' z, (A.runWithCount p) z := by
        rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => ENNReal.toReal_nonneg) hsumm]
        refine tsum_congr fun z => ENNReal.ofReal_toReal (hne z)
      rw [hts] at hconv
      exact ENNReal.ofReal_eq_one.1 hconv
    rw [← h1]
    refine (tsum_eq_sum fun z hz => ?_).symm
    have hz' : z ∉ (A.runWithCount p).support := by
      simpa [S, Set.Finite.mem_toFinset] using hz
    rw [((A.runWithCount p).apply_eq_zero_iff z).2 hz', ENNReal.toReal_zero]
  rw [hsum]
  calc ∑ z ∈ S, ((A.runWithCount p) z).toReal * (z.2 : ℝ)
      ≤ ∑ z ∈ S, ((A.runWithCount p) z).toReal * (A.maxDepth : ℝ) := by
        refine Finset.sum_le_sum fun z hz => ?_
        have hzs : z ∈ (A.runWithCount p).support := by
          simpa [S, Set.Finite.mem_toFinset] using hz
        exact mul_le_mul_of_nonneg_left
          (Nat.cast_le.2 (A.mem_support_runWithCount_snd_le_maxDepth p hzs))
          ENNReal.toReal_nonneg
    _ = (∑ z ∈ S, ((A.runWithCount p) z).toReal) * (A.maxDepth : ℝ) :=
        (Finset.sum_mul _ _ _).symm
    _ = (A.maxDepth : ℝ) := by rw [hmass, one_mul]

theorem expectedQueries_mix (q : I) (A B : RandQueryAlg n α) (p : Fin n → I) :
    (mix q A B).expectedQueries p =
      (q : ℝ) * A.expectedQueries p + (1 - (q : ℝ)) * B.expectedQueries p := by
  classical
  let SA := (A.support_runWithCount_finite p).toFinset
  let SB := (B.support_runWithCount_finite p).toFinset
  let S := SA ∪ SB
  have hS : ∀ z ∉ S, ((mix q A B).runWithCount p) z = 0 := by
    intro z hz
    rw [PMF.apply_eq_zero_iff]
    intro hzm
    rw [runWithCount_mix, PMF.mem_support_bind_iff] at hzm
    rcases hzm with ⟨b, _, hb⟩
    apply hz
    cases b
    · exact Finset.mem_union_right _ (by simpa [SB, Set.Finite.mem_toFinset] using hb)
    · exact Finset.mem_union_left _ (by simpa [SA, Set.Finite.mem_toFinset] using hb)
  have hA : A.expectedQueries p = ∑ z ∈ S, ((A.runWithCount p) z).toReal * (z.2 : ℝ) := by
    rw [expectedQueries]
    refine tsum_eq_sum fun z hz => ?_
    have hzA : z ∉ (A.runWithCount p).support := fun h =>
      hz (Finset.mem_union_left _ (by simpa [SA, Set.Finite.mem_toFinset] using h))
    rw [((A.runWithCount p).apply_eq_zero_iff z).2 hzA, ENNReal.toReal_zero, zero_mul]
  have hB : B.expectedQueries p = ∑ z ∈ S, ((B.runWithCount p) z).toReal * (z.2 : ℝ) := by
    rw [expectedQueries]
    refine tsum_eq_sum fun z hz => ?_
    have hzB : z ∉ (B.runWithCount p).support := fun h =>
      hz (Finset.mem_union_right _ (by simpa [SB, Set.Finite.mem_toFinset] using h))
    rw [((B.runWithCount p).apply_eq_zero_iff z).2 hzB, ENNReal.toReal_zero, zero_mul]
  have hM : (mix q A B).expectedQueries p =
      ∑ z ∈ S, (((mix q A B).runWithCount p) z).toReal * (z.2 : ℝ) := by
    rw [expectedQueries]
    refine tsum_eq_sum fun z hz => ?_
    rw [hS z hz, ENNReal.toReal_zero, zero_mul]
  rw [hM, hA, hB, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  have happly : (((mix q A B).runWithCount p) z).toReal =
      (q : ℝ) * ((A.runWithCount p) z).toReal +
        (1 - (q : ℝ)) * ((B.runWithCount p) z).toReal := by
    rw [runWithCount_mix, PMF.bind_apply, tsum_fintype, Fintype.sum_bool,
      ENNReal.toReal_add (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))
        (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)),
      ENNReal.toReal_mul, ENNReal.toReal_mul]
    simp [coin_apply_toReal]
  rw [happly]
  ring

theorem expectedQueries_uniformDone {m : ℕ} [NeZero m] (p : Fin n → I) :
    (uniformDone (n := n) (m := m)).expectedQueries p = 0 := by
  have h0 : (uniformDone (n := n) (m := m)).maxDepth = 0 := by
    classical
    refine Nat.eq_zero_of_le_zero (Finset.sup_le fun t ht => ?_)
    rw [Set.Finite.mem_toFinset] at ht
    rw [uniformDone, PMF.mem_support_map_iff] at ht
    rcases ht with ⟨x, _, rfl⟩
    exact le_rfl
  have hle := (uniformDone (n := n) (m := m)).expectedQueries_le_maxDepth p
  rw [h0, Nat.cast_zero] at hle
  have hge : 0 ≤ (uniformDone (n := n) (m := m)).expectedQueries p :=
    tsum_nonneg fun z => mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _)
  linarith

theorem successProb_uniformDone_fixedNoise {n : ℕ} [NeZero (n - 1)] {τ ε : ℝ}
    (hτ0 : 0 < τ) (hτ1 : τ < 1) (hε0 : 0 < ε) (hε : ε ≤ min τ (1 - τ) / 2)
    (xStar : Fin (n - 1)) :
    (uniformDone (n := n) (m := n - 1)).successProb
        (fixedNoiseProbs τ ε hτ0 hτ1 hε0 hε xStar) τ ε = 1 / ((n - 1 : ℕ) : ℝ) := by
  rw [successProb, runWithCount, uniformDone, PMF.bind_map]
  have hrun : (uniformOfFintype (Fin (n - 1))).bind
      ((fun t => QueryTree.runWithCount (fixedNoiseProbs τ ε hτ0 hτ1 hε0 hε xStar) t) ∘
        QueryTree.done) =
      (uniformOfFintype (Fin (n - 1))).map (fun x => (x, 0)) := by
    rfl
  rw [hrun, PMF.toOuterMeasure_map_apply]
  have hpre : ((fun x : Fin (n - 1) => (x, 0)) ⁻¹'
      {z | IsGoodInterval (fixedNoiseProbs τ ε hτ0 hτ1 hε0 hε xStar) τ ε z.1}) = {xStar} := by
    ext x
    simp [isGoodInterval_fixedNoiseProbs_iff hτ0 hτ1 hε0 hε xStar x]
  rw [hpre, PMF.toOuterMeasure_apply_singleton, uniformOfFintype_apply, Fintype.card_fin]
  rw [ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div]

theorem probQueriesGe_eq_zero_of_maxDepth_lt (A : RandQueryAlg n α) (p : Fin n → I)
    {bound : ℝ} (h : (A.maxDepth : ℝ) < bound) :
    A.probQueriesGe p bound = 0 := by
  rw [probQueriesGe]
  have hzero : (A.runWithCount p).toOuterMeasure {z | bound ≤ (z.2 : ℝ)} = 0 := by
    rw [PMF.toOuterMeasure_apply, tsum_eq_zero_iff]
    intro z
    by_cases hz : z ∈ ({z : α × ℕ | bound ≤ (z.2 : ℝ)})
    · rw [Set.indicator_of_mem hz, PMF.apply_eq_zero_iff]
      intro hmem
      have hle : (z.2 : ℝ) ≤ (A.maxDepth : ℝ) :=
        Nat.cast_le.2 (A.mem_support_runWithCount_snd_le_maxDepth p hmem)
      exact absurd hz (by change ¬ (bound ≤ (z.2 : ℝ)); linarith)
    · rw [Set.indicator_of_notMem hz]
  rw [hzero, ENNReal.toReal_zero]

theorem successProb_truncate_ge (A : RandQueryAlg n (Fin (n - 1))) (p : Fin n → I)
    (default : Fin (n - 1)) (m : ℕ) (τ ε : ℝ) :
    A.successProb p τ ε - A.probQueriesGe p ((m : ℝ) + 1) ≤
      (A.truncate default m).successProb p τ ε := by
  let μ := A.runWithCount p
  let G : Set (Fin (n - 1) × ℕ) := {z | IsGoodInterval p τ ε z.1}
  let H : Set (Fin (n - 1) × ℕ) := {z | ((m : ℝ) + 1) ≤ (z.2 : ℝ)}
  let L : Set (Fin (n - 1) × ℕ) := {z | IsGoodInterval p τ ε z.1 ∧ z.2 ≤ m}
  have hsub : G ⊆ L ∪ H := by
    rintro ⟨a, k⟩ ha
    by_cases hk : k ≤ m
    · exact Or.inl ⟨ha, hk⟩
    · refine Or.inr ?_
      change ((m : ℝ) + 1) ≤ (k : ℝ)
      exact_mod_cast Nat.succ_le_of_lt (not_le.1 hk)
  have hunion : (μ.toOuterMeasure G).toReal ≤
      (μ.toOuterMeasure L).toReal + (μ.toOuterMeasure H).toReal := by
    have h1 := MeasureTheory.measure_mono (μ := μ.toOuterMeasure) hsub
    have h2 := MeasureTheory.measure_union_le (μ := μ.toOuterMeasure) L H
    have h12 := h1.trans h2
    have htop := ENNReal.add_ne_top.2 ⟨toOuterMeasure_ne_top μ L, toOuterMeasure_ne_top μ H⟩
    have htr := ENNReal.toReal_mono htop h12
    rwa [ENNReal.toReal_add (toOuterMeasure_ne_top μ L) (toOuterMeasure_ne_top μ H)] at htr
  have htrunc : μ.toOuterMeasure L ≤
      ((A.truncate default m).runWithCount p).toOuterMeasure G := by
    simp only [μ, runWithCount, truncate, PMF.bind_map, PMF.toOuterMeasure_bind_apply]
    exact tsum_le_tsum fun t => mul_le_mul_right
      (QueryTree.toOuterMeasure_runWithCount_truncate_ge p default (IsGoodInterval p τ ε) m t) _
  have htrunc' : (μ.toOuterMeasure L).toReal ≤
      (((A.truncate default m).runWithCount p).toOuterMeasure G).toReal :=
    ENNReal.toReal_mono (toOuterMeasure_ne_top _ _) htrunc
  change (μ.toOuterMeasure G).toReal - (μ.toOuterMeasure H).toReal ≤
    (((A.truncate default m).runWithCount p).toOuterMeasure G).toReal
  linarith

end RandQueryAlg

/-! ### Binary Asymmetric Channel and Interactive Feedback Communication Protocols (§5) -/

/-- The `(τ, ε)`-binary asymmetric channel: on input `false` it outputs `true` with probability
`τ - ε`, and on input `true` it outputs `true` with probability `τ + ε`. -/
public noncomputable def bacChannel (τ ε : ℝ)
    (hτ0 : 0 < τ) (hτ1 : τ < 1) (hε0 : 0 < ε) (hε : ε ≤ min τ (1 - τ) / 2) :
    Bool → PMF Bool
  | false => coin ⟨τ - ε, by
      have h1 : ε ≤ τ / 2 := hε.trans (div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two)
      constructor <;> linarith⟩
  | true => coin ⟨τ + ε, by
      have h2 : ε ≤ (1 - τ) / 2 :=
        hε.trans (div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two)
      constructor <;> linarith⟩

/-- A deterministic interactive feedback code of blocklength `m` for transmitting a message in
`Fin M` over a binary memoryless channel with perfect noiseless feedback. -/
@[ext]
public structure FeedbackCode (M m : ℕ) where
  /-- Encoder at channel use `t`: chooses the input bit from the message and past outputs. -/
  encode : (t : ℕ) → t < m → Fin M → (Fin t → Bool) → Bool
  /-- Decoder producing an estimated message from the `m` received channel outputs. -/
  decode : (Fin m → Bool) → Fin M

/-- Prefix transcript distribution of deterministic feedback code `C` after `t ≤ m` channel uses. -/
public noncomputable def FeedbackCode.transcriptPrefixPMF {M m : ℕ} (W : Bool → PMF Bool)
    (C : FeedbackCode M m) (x : Fin M) : (t : ℕ) → t ≤ m → PMF (Fin t → Bool)
  | 0, _ => PMF.pure Fin.elim0
  | t + 1, ht =>
      (C.transcriptPrefixPMF W x t (Nat.le_of_succ_le ht)).bind fun h =>
        (W (C.encode t ht x h)).map (Fin.snoc h)

/-- Transcript distribution of a deterministic feedback code `C` over binary channel `W` on
message `x : Fin M`. -/
public noncomputable def FeedbackCode.transcriptPMF {M m : ℕ} (W : Bool → PMF Bool)
    (C : FeedbackCode M m) (x : Fin M) : PMF (Fin m → Bool) :=
  C.transcriptPrefixPMF W x m le_rfl

theorem FeedbackCode.transcriptPrefixPMF_zero {M m : ℕ} (W : Bool → PMF Bool)
    (C : FeedbackCode M m) (x : Fin M) (h0 : 0 ≤ m) :
    C.transcriptPrefixPMF W x 0 h0 = PMF.pure Fin.elim0 := by rfl

theorem FeedbackCode.transcriptPrefixPMF_succ {M m : ℕ} (W : Bool → PMF Bool)
    (C : FeedbackCode M m) (x : Fin M) (t : ℕ) (ht : t + 1 ≤ m) :
    C.transcriptPrefixPMF W x (t + 1) ht =
      (C.transcriptPrefixPMF W x t (Nat.le_of_succ_le ht)).bind fun h =>
        (W (C.encode t ht x h)).map (Fin.snoc h) := by rfl

theorem FeedbackCode.transcriptPMF_eq_prefix {M m : ℕ} (W : Bool → PMF Bool)
    (C : FeedbackCode M m) (x : Fin M) :
    C.transcriptPMF W x = C.transcriptPrefixPMF W x m le_rfl := by rfl

theorem bacChannel_apply_toReal (τ ε : ℝ) (hτ0 : 0 < τ) (hτ1 : τ < 1) (hε0 : 0 < ε)
    (hε : ε ≤ min τ (1 - τ) / 2) (x y : Bool) :
    (bacChannel τ ε hτ0 hτ1 hε0 hε x y).toReal =
      match x, y with
      | false, true => τ - ε
      | false, false => 1 - (τ - ε)
      | true, true => τ + ε
      | true, false => 1 - (τ + ε) := by
  cases x <;> cases y <;> simp [bacChannel, coin_apply_toReal]

theorem bacChannel_decide_eq_coin {n : ℕ} {τ ε : ℝ}
    (hτ0 : 0 < τ) (hτ1 : τ < 1) (hε0 : 0 < ε) (hε : ε ≤ min τ (1 - τ) / 2)
    (xStar : Fin (n - 1)) (c : Fin n) :
    bacChannel τ ε hτ0 hτ1 hε0 hε (decide (xStar.1 < c.1)) =
      coin (fixedNoiseProbs τ ε hτ0 hτ1 hε0 hε xStar c) := by
  by_cases h : xStar.1 < c.1
  · have hnot : ¬ (c.1 ≤ xStar.1) := by omega
    simp [h, hnot, bacChannel, fixedNoiseProbs]
  · have hle : c.1 ≤ xStar.1 := by omega
    simp [h, hle, bacChannel, fixedNoiseProbs]

/-- Error probability of deterministic feedback code `C` on message `x`. -/
public noncomputable def FeedbackCode.errorProbOn {M m : ℕ} (W : Bool → PMF Bool)
    (C : FeedbackCode M m) (x : Fin M) : ℝ :=
  ((C.transcriptPMF W x).toOuterMeasure {y | C.decode y ≠ x}).toReal

theorem FeedbackCode.errorProbOn_eq {M m : ℕ} (W : Bool → PMF Bool)
    (C : FeedbackCode M m) (x : Fin M) :
    C.errorProbOn W x = ((C.transcriptPMF W x).toOuterMeasure {y | C.decode y ≠ x}).toReal := by
  rfl

/-- A shared-randomness feedback communication protocol over a binary channel: a finitely
supported distribution over deterministic feedback codes `FeedbackCode M m`. -/
@[ext]
public structure SharedRandFeedbackProtocol (M m : ℕ) where
  /-- Shared-randomness distribution over deterministic feedback codes. -/
  dist : PMF (FeedbackCode M m)
  /-- Finiteness of shared-randomness support. -/
  finite_support : dist.support.Finite

/-- Worst-case error probability of a shared-randomness feedback protocol on message `x`. -/
public noncomputable def SharedRandFeedbackProtocol.errorProbOn {M m : ℕ} (W : Bool → PMF Bool)
    (P : SharedRandFeedbackProtocol M m) (x : Fin M) : ℝ :=
  ((P.dist.bind fun C => (C.transcriptPMF W x).map C.decode).toOuterMeasure {x' | x' ≠ x}).toReal

theorem SharedRandFeedbackProtocol.errorProbOn_eq {M m : ℕ} (W : Bool → PMF Bool)
    (P : SharedRandFeedbackProtocol M m) (x : Fin M) :
    P.errorProbOn W x =
      ((P.dist.bind fun C => (C.transcriptPMF W x).map C.decode).toOuterMeasure
        {x' | x' ≠ x}).toReal := by rfl

/-- Average error probability of a shared-randomness feedback protocol over a uniformly random
message in `Fin M` (`0 < M`). -/
public noncomputable def SharedRandFeedbackProtocol.avgErrorProb {M m : ℕ} (W : Bool → PMF Bool)
    (P : SharedRandFeedbackProtocol M m) : ℝ :=
  (∑ x : Fin M, P.errorProbOn W x) / (M : ℝ)

theorem SharedRandFeedbackProtocol.avgErrorProb_eq {M m : ℕ} (W : Bool → PMF Bool)
    (P : SharedRandFeedbackProtocol M m) :
    P.avgErrorProb W = (∑ x : Fin M, P.errorProbOn W x) / (M : ℝ) := by rfl

end Papers.arxiv_2311_00840
