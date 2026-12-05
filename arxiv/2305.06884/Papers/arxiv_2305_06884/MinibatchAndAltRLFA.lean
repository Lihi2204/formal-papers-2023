module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shubhanshu Shekhar, Ziyu Xu, Zachary C. Lipton, Pierre J. Liang, and Aaditya Ramdas,
"Risk-limiting Financial Audits via Weighted Sampling without Replacement", arXiv:2305.06884 (v1),
https://arxiv.org/abs/2305.06884. Original paper copyright (c) 2023 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical definitions,
statements, and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import PaperLib.Statistics.Sequential.ConfidenceSequence
public import Papers.arxiv_2305_06884.SequentialBettingCS
public import Papers.arxiv_2305_06884.WoRSpaceModel

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.Tactic.FinCases

/-!
# Minibatch Betting Confidence Sequences, Testing-Based RLFA, and Shifted Remaining CS

Formalization of Appendix A.3 and Appendix C of `arXiv:2305.06884v1` under standard Lean axioms:

1. **Minibatch WoR & averaged betting CS (Appendix A.3)**: `restrictedDist`,
   `IsMinibatchWoRSampling`, `minibatchWealth`, `isTestMartingale_minibatchWealth`, `minibatchCS`.
2. **Testing-based RLFA & shifted remaining CS (Appendix C)**: `testingStopTime`, `testingRejects`,
   `auditedFrac`, `shiftedRemainingCS`.

## Main declarations

- `Papers.arxiv_2305_06884.restrictedDist`, `Papers.arxiv_2305_06884.IsMinibatchWoRSampling`,
  `Papers.arxiv_2305_06884.minibatchWealth`, `Papers.arxiv_2305_06884.minibatchCS`,
  `Papers.arxiv_2305_06884.isTestMartingale_minibatchWealth`,
  `Papers.arxiv_2305_06884.minibatchCS_isAuditConfidenceSeq`.
- `Papers.arxiv_2305_06884.testingStopTime`, `Papers.arxiv_2305_06884.testingRejects`,
  `Papers.arxiv_2305_06884.testingRejects_power_of_lt_width`,
  `Papers.arxiv_2305_06884.counterexample_testingRLFA_prob_one`,
  `Papers.arxiv_2305_06884.testingConfirm_prob_ge_one_sub_delta`,
  `Papers.arxiv_2305_06884.testingConfirm_prob_one_of_zero_miscoverage`.
- `Papers.arxiv_2305_06884.auditedFrac`, `Papers.arxiv_2305_06884.shiftedRemainingCS`,
  `Papers.arxiv_2305_06884.shiftedRemainingCS_coverage_prob_le`,
  `Papers.arxiv_2305_06884.setWidth_shiftedRemainingCS`.

## Source correspondence
- `tex/appendix.tex`: `\label{appendix:minibatch}` (lines 36–50) and
  `\label{sec:alt-defs}` (lines 81–89).

## Formalization Notes
- Appendix C (`\label{sec:alt-defs}`, lines 85–86) states that testing-based RLFA confirms a true
  null `m* ≤ ε` with probability `1` for any `(1 - δ)`-CS. When `δ > 0`, miscoverage allows `C_t`
  to lie in `(ε, 1]` before `N` (`counterexample_testingRLFA_prob_one` gives an `N = 2`
  `combinedCS` instance with `m* = 1/2`, `ε = 1/2`, `δ = 1/3`, `setWidth (C 2 ω) = 0`, and
  rejection probability `1 / 3`); `testingConfirm_prob_ge_one_sub_delta` proves the sharp `1 - δ`
  bound, and `testingConfirm_prob_one_of_zero_miscoverage` recovers probability `1` when `δ = 0`.
-/

@[expose] public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2305_06884

noncomputable section

/-! ### 1. Minibatch WoR sampling and restricted distributions (Appendix A.3) -/

/-- Restriction of `q : Fin N → ℝ` to `S`: `q(i) / ∑ j ∈ S, q(j)` on `S` and `0` outside `S`. -/
def restrictedDist {N : ℕ} (S : Finset (Fin N)) (q : Fin N → ℝ) (i : Fin N) : ℝ :=
  if i ∈ S then q i / (∑ j ∈ S, q j) else 0

@[grind =]
lemma restrictedDist_def {N : ℕ} (S : Finset (Fin N)) (q : Fin N → ℝ) (i : Fin N) :
    restrictedDist S q i = if i ∈ S then q i / (∑ j ∈ S, q j) else 0 := rfl

@[simp, grind =]
lemma restrictedDist_of_mem {N : ℕ} {S : Finset (Fin N)} (q : Fin N → ℝ) {i : Fin N}
    (hi : i ∈ S) : restrictedDist S q i = q i / (∑ j ∈ S, q j) := by
  simp [restrictedDist_def, hi]

@[simp, grind =]
lemma restrictedDist_of_notMem {N : ℕ} {S : Finset (Fin N)} (q : Fin N → ℝ) {i : Fin N}
    (hi : i ∉ S) : restrictedDist S q i = 0 := by
  simp [restrictedDist_def, hi]

theorem isRemainingDist_restrictedDist {N : ℕ} {S : Finset (Fin N)} {q : Fin N → ℝ}
    (hq : ∀ i ∈ S, 0 ≤ q i) (hsum : 0 < ∑ j ∈ S, q j) :
    IsRemainingDist S (restrictedDist S q) := by
  refine ⟨fun i ↦ ?_, fun i hi ↦ restrictedDist_of_notMem q hi, ?_⟩
  · by_cases hi : i ∈ S
    · rw [restrictedDist_of_mem q hi]; exact div_nonneg (hq i hi) hsum.le
    · rw [restrictedDist_of_notMem q hi]
  · rw [Finset.sum_congr rfl (fun i hi ↦ restrictedDist_of_mem q hi), ← Finset.sum_div,
      div_self hsum.ne']

theorem restrictedDist_eq_self {N : ℕ} {S : Finset (Fin N)} {q : Fin N → ℝ}
    (hq : IsRemainingDist S q) : restrictedDist S q = q := by
  ext i; by_cases hi : i ∈ S
  · rw [restrictedDist_of_mem q hi, hq.sum_eq_one, div_one]
  · rw [restrictedDist_of_notMem q hi, hq.eq_zero_of_notMem hi]

/-- Linearized 1-based step index `(t - 1) * B + j` for batch `t ≥ 1` and draw `j ∈ [1, B]`. -/
def flatBatchIdx (B t j : ℕ) : ℕ := (t - 1) * B + j

@[grind =]
lemma flatBatchIdx_def (B t j : ℕ) : flatBatchIdx B t j = (t - 1) * B + j := rfl

private lemma flatBatchIdx_pos {B t j : ℕ} (hj : 1 ≤ j) : 1 ≤ flatBatchIdx B t j := by
  rw [flatBatchIdx_def]; omega

private lemma flatBatchIdx_le {B T t j : ℕ} (ht1 : 1 ≤ t) (htT : t ≤ T) (hjB : j ≤ B) :
    flatBatchIdx B t j ≤ T * B := by
  rw [flatBatchIdx_def]
  have h : (t - 1) * B + B = t * B := by rw [← add_one_mul, Nat.sub_add_cancel ht1]
  exact (Nat.add_le_add_left hjB _).trans (h ▸ Nat.mul_le_mul_right B htT)

private lemma flatBatchIdx_mem_Icc {B T t j : ℕ} (ht : t ∈ Finset.Icc 1 T)
    (hj : j ∈ Finset.Icc 1 B) : flatBatchIdx B t j ∈ Finset.Icc 1 (T * B) :=
  Finset.mem_Icc.mpr ⟨flatBatchIdx_pos (Finset.mem_Icc.mp hj).1,
    flatBatchIdx_le (Finset.mem_Icc.mp ht).1 (Finset.mem_Icc.mp ht).2 (Finset.mem_Icc.mp hj).2⟩

private lemma batch_mul_le_flatBatchIdx_pred (B t : ℕ) {j : ℕ} (hj : 1 ≤ j) :
    (t - 1) * B ≤ flatBatchIdx B t j - 1 := by rw [flatBatchIdx_def]; omega

private lemma flatBatchIdx_pred_div {B t j : ℕ} (ht : 1 ≤ t) (hj1 : 1 ≤ j) (hjB : j ≤ B) :
    (flatBatchIdx B t j - 1) / B + 1 = t := by
  have hB : 0 < B := by omega
  rw [show flatBatchIdx B t j - 1 = (t - 1) * B + (j - 1) by rw [flatBatchIdx_def]; omega,
    Nat.add_comm ((t - 1) * B), Nat.add_mul_div_right _ _ hB, Nat.div_eq_of_lt (by omega),
    Nat.zero_add, Nat.sub_add_cancel ht]

private lemma flatBatchIdx_pred_mod {B t j : ℕ} (hj1 : 1 ≤ j) (hjB : j ≤ B) :
    (flatBatchIdx B t j - 1) % B + 1 = j := by
  rw [show flatBatchIdx B t j - 1 = (t - 1) * B + (j - 1) by rw [flatBatchIdx_def]; omega,
    Nat.add_comm ((t - 1) * B), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]; omega

private lemma flatBatchIdx_unflatten {B k : ℕ} (hk : 1 ≤ k) :
    flatBatchIdx B ((k - 1) / B + 1) ((k - 1) % B + 1) = k := by
  rw [flatBatchIdx_def, Nat.add_sub_cancel, Nat.mul_comm, ← add_assoc, Nat.div_add_mod]; omega

private lemma unflatten_div_mem_Icc {B T k : ℕ} (hk : k ∈ Finset.Icc 1 (T * B)) :
    (k - 1) / B + 1 ∈ Finset.Icc 1 T :=
  Finset.mem_Icc.mpr ⟨Nat.succ_pos _, Nat.div_lt_of_lt_mul
    (by rw [mul_comm]; have := Finset.mem_Icc.mp hk; omega)⟩

private lemma unflatten_mod_mem_Icc {B : ℕ} (k : ℕ) (hB : 1 ≤ B) :
    (k - 1) % B + 1 ∈ Finset.Icc 1 B := Finset.mem_Icc.mpr ⟨Nat.succ_pos _, Nat.mod_lt _ hB⟩

@[simp, grind =]
lemma flatBatchIdx_batch_one {t : ℕ} (ht : 1 ≤ t) : flatBatchIdx 1 t 1 = t := by
  rw [flatBatchIdx_def]; omega

/-- Unflattening a 1-based step index `k` into batch-indexed sampled transactions. -/
def unflattenIndex {N : ℕ} {Ω : Type*} (B : ℕ) (I : ℕ → ℕ → Ω → Fin N) (k : ℕ) (ω : Ω) :
    Fin N := I ((k - 1) / B + 1) ((k - 1) % B + 1) ω

@[grind =]
lemma unflattenIndex_def {N : ℕ} {Ω : Type*} (B : ℕ) (I : ℕ → ℕ → Ω → Fin N) (k : ℕ) (ω : Ω) :
    unflattenIndex B I k ω = I ((k - 1) / B + 1) ((k - 1) % B + 1) ω := rfl

@[simp, grind =]
lemma unflattenIndex_flatBatchIdx {N : ℕ} {Ω : Type*} (B : ℕ) (I : ℕ → ℕ → Ω → Fin N)
    {t j : ℕ} (ht : 1 ≤ t) (hj1 : 1 ≤ j) (hjB : j ≤ B) (ω : Ω) :
    unflattenIndex B I (flatBatchIdx B t j) ω = I t j ω := by
  rw [unflattenIndex_def, flatBatchIdx_pred_div ht hj1 hjB, flatBatchIdx_pred_mod hj1 hjB]

@[simp, grind =]
lemma unflattenIndex_batch_one {N : ℕ} {Ω : Type*} (I : ℕ → ℕ → Ω → Fin N) {k : ℕ}
    (hk : 1 ≤ k) (ω : Ω) : unflattenIndex 1 I k ω = I k 1 ω := by
  rw [unflattenIndex_def, Nat.div_one, Nat.mod_one, Nat.sub_add_cancel hk, zero_add]

/-- Remaining unaudited indices before within-batch draw `(t, j)`. -/
def minibatchRemaining {N : ℕ} {Ω : Type*} (I : ℕ → ℕ → Ω → Fin N) (B t j : ℕ) (ω : Ω) :
    Finset (Fin N) := remainingIndices (unflattenIndex B I) (flatBatchIdx B t j) ω

@[grind =]
lemma minibatchRemaining_def {N : ℕ} {Ω : Type*} (I : ℕ → ℕ → Ω → Fin N) (B t j : ℕ) (ω : Ω) :
    minibatchRemaining I B t j ω =
      remainingIndices (unflattenIndex B I) (flatBatchIdx B t j) ω := rfl

@[simp, grind =]
lemma minibatchRemaining_one {N : ℕ} {Ω : Type*} (I : ℕ → ℕ → Ω → Fin N) (B : ℕ) (ω : Ω) :
    minibatchRemaining I B 1 1 ω = Finset.univ := by
  rw [minibatchRemaining_def, flatBatchIdx_def]; simp

/-- Flattened restricted batch distribution at step `k`. -/
def flattenedBatchDist {N : ℕ} {Ω : Type*} (I : ℕ → ℕ → Ω → Fin N) (q : ℕ → Ω → Fin N → ℝ)
    (B k : ℕ) (ω : Ω) : Fin N → ℝ :=
  restrictedDist (remainingIndices (unflattenIndex B I) k ω) (q ((k - 1) / B + 1) ω)

@[grind =]
lemma flattenedBatchDist_def {N : ℕ} {Ω : Type*} (I : ℕ → ℕ → Ω → Fin N)
    (q : ℕ → Ω → Fin N → ℝ) (B k : ℕ) (ω : Ω) :
    flattenedBatchDist I q B k ω =
      restrictedDist (remainingIndices (unflattenIndex B I) k ω) (q ((k - 1) / B + 1) ω) := rfl

@[simp, grind =]
lemma flattenedBatchDist_flatBatchIdx {N : ℕ} {Ω : Type*} (I : ℕ → ℕ → Ω → Fin N)
    (q : ℕ → Ω → Fin N → ℝ) (B : ℕ) {t j : ℕ} (ht : 1 ≤ t) (hj1 : 1 ≤ j) (hjB : j ≤ B)
    (ω : Ω) :
    flattenedBatchDist I q B (flatBatchIdx B t j) ω =
      restrictedDist (minibatchRemaining I B t j ω) (q t ω) := by
  rw [flattenedBatchDist_def, flatBatchIdx_pred_div ht hj1 hjB, minibatchRemaining_def]

/-- Coarsened batch-level filtration `ℱ_t = 𝒢_{t * B}` recording information after batch `t`. -/
def minibatchBatchFiltration {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (𝒢 : Filtration ℕ mΩ) (B : ℕ) : Filtration ℕ mΩ where
  seq t := 𝒢 (t * B)
  mono' _ _ hst := 𝒢.mono (Nat.mul_le_mul_right B hst)
  le' t := 𝒢.le (t * B)

@[grind =]
lemma minibatchBatchFiltration_apply {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (𝒢 : Filtration ℕ mΩ) (B t : ℕ) : minibatchBatchFiltration 𝒢 B t = 𝒢 (t * B) := rfl

/-- Minibatch sequential adaptive WoR sampling specification on `(Ω, 𝒢, P)` for `T` batches of
size `B` (`T * B ≤ N`). -/
def IsMinibatchWoRSampling {N : ℕ} (B T : ℕ) {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (𝒢 : Filtration ℕ mΩ) (P : Measure Ω) (I : ℕ → ℕ → Ω → Fin N)
    (q : ℕ → Ω → Fin N → ℝ) : Prop :=
  1 ≤ B ∧ T * B ≤ N ∧
    ∀ t ∈ Finset.Icc 1 T,
      (∀ i : Fin N, StronglyMeasurable[𝒢 ((t - 1) * B)] (fun ω ↦ q t ω i)) ∧
      (∀ ω, IsRemainingDist (minibatchRemaining I B t 1 ω) (q t ω)) ∧
      ∀ j ∈ Finset.Icc 1 B,
        Measurable[𝒢 (flatBatchIdx B t j)] (I t j) ∧
        (∀ i : Fin N, StronglyMeasurable[𝒢 (flatBatchIdx B t j - 1)]
          (fun ω ↦ restrictedDist (minibatchRemaining I B t j ω) (q t ω) i)) ∧
        (∀ ω, IsRemainingDist (minibatchRemaining I B t j ω)
          (restrictedDist (minibatchRemaining I B t j ω) (q t ω))) ∧
        (∀ i : Fin N, P[{ω | I t j ω = i}.indicator (fun _ ↦ (1 : ℝ)) |
          𝒢 (flatBatchIdx B t j - 1)] =ᵐ[P]
          fun ω ↦ restrictedDist (minibatchRemaining I B t j ω) (q t ω) i)

lemma isMinibatchWoRSampling_iff {N : ℕ} (B T : ℕ) {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (𝒢 : Filtration ℕ mΩ) (P : Measure Ω) (I : ℕ → ℕ → Ω → Fin N)
    (q : ℕ → Ω → Fin N → ℝ) :
    IsMinibatchWoRSampling B T 𝒢 P I q ↔
      1 ≤ B ∧ T * B ≤ N ∧
        ∀ t ∈ Finset.Icc 1 T,
          (∀ i : Fin N, StronglyMeasurable[𝒢 ((t - 1) * B)] (fun ω ↦ q t ω i)) ∧
          (∀ ω, IsRemainingDist (minibatchRemaining I B t 1 ω) (q t ω)) ∧
          ∀ j ∈ Finset.Icc 1 B,
            Measurable[𝒢 (flatBatchIdx B t j)] (I t j) ∧
            (∀ i : Fin N, StronglyMeasurable[𝒢 (flatBatchIdx B t j - 1)]
              (fun ω ↦ restrictedDist (minibatchRemaining I B t j ω) (q t ω) i)) ∧
            (∀ ω, IsRemainingDist (minibatchRemaining I B t j ω)
              (restrictedDist (minibatchRemaining I B t j ω) (q t ω))) ∧
            (∀ i : Fin N, P[{ω | I t j ω = i}.indicator (fun _ ↦ (1 : ℝ)) |
              𝒢 (flatBatchIdx B t j - 1)] =ᵐ[P]
              fun ω ↦ restrictedDist (minibatchRemaining I B t j ω) (q t ω) i) := Iff.rfl

theorem isMinibatchWoRSampling_of_isSequentialWoRSampling {N B T : ℕ} {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {𝒢 : Filtration ℕ mΩ} {P : Measure Ω}
    {I : ℕ → ℕ → Ω → Fin N} {q : ℕ → Ω → Fin N → ℝ}
    (hB : 1 ≤ B) (hTB : T * B = N)
    (hq_meas : ∀ t ∈ Finset.Icc 1 T, ∀ i : Fin N,
      StronglyMeasurable[𝒢 ((t - 1) * B)] (fun ω ↦ q t ω i))
    (hq_rem : ∀ t ∈ Finset.Icc 1 T, ∀ ω, IsRemainingDist (minibatchRemaining I B t 1 ω) (q t ω))
    (hWoR : IsSequentialWoRSampling 𝒢 P (unflattenIndex B I) (flattenedBatchDist I q B)) :
    IsMinibatchWoRSampling B T 𝒢 P I q := by
  refine ⟨hB, hTB.le, fun t ht ↦ ⟨hq_meas t ht, hq_rem t ht, fun j hj ↦ ?_⟩⟩
  rcases Finset.mem_Icc.mp ht with ⟨ht1, _⟩; rcases Finset.mem_Icc.mp hj with ⟨hj1, hjB⟩
  have hstep := hWoR (flatBatchIdx B t j) (hTB ▸ flatBatchIdx_mem_Icc ht hj)
  have hI_eq : unflattenIndex B I (flatBatchIdx B t j) = I t j :=
    funext fun ω ↦ unflattenIndex_flatBatchIdx B I ht1 hj1 hjB ω
  have hq_eq (ω : Ω) := flattenedBatchDist_flatBatchIdx I q B ht1 hj1 hjB ω
  rw [hI_eq] at hstep; simp_rw [hq_eq] at hstep; exact hstep

private lemma IsMinibatchWoRSampling.flat_step {N B T : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {𝒢 : Filtration ℕ mΩ} {P : Measure Ω} {I : ℕ → ℕ → Ω → Fin N} {q : ℕ → Ω → Fin N → ℝ}
    (hMB : IsMinibatchWoRSampling B T 𝒢 P I q) {k : ℕ} (hk : k ∈ Finset.Icc 1 (T * B)) :
    Measurable[𝒢 k] (unflattenIndex B I k) ∧
      (∀ i : Fin N, StronglyMeasurable[𝒢 (k - 1)] (fun ω ↦ flattenedBatchDist I q B k ω i)) ∧
      (∀ ω, IsRemainingDist (remainingIndices (unflattenIndex B I) k ω)
        (flattenedBatchDist I q B k ω)) ∧
      (∀ i : Fin N, P[{ω | unflattenIndex B I k ω = i}.indicator (fun _ ↦ (1 : ℝ)) |
        𝒢 (k - 1)] =ᵐ[P] fun ω ↦ flattenedBatchDist I q B k ω i) := by
  have hstep := (hMB.2.2 _ (unflatten_div_mem_Icc hk)).2.2 _ (unflatten_mod_mem_Icc k hMB.1)
  have hk_eq : flatBatchIdx B ((k - 1) / B + 1) ((k - 1) % B + 1) = k :=
    flatBatchIdx_unflatten (Finset.mem_Icc.mp hk).1
  have hI_eq : I ((k - 1) / B + 1) ((k - 1) % B + 1) = unflattenIndex B I k := rfl
  have hrem_eq (ω : Ω) : minibatchRemaining I B ((k - 1) / B + 1) ((k - 1) % B + 1) ω =
      remainingIndices (unflattenIndex B I) k ω := by rw [minibatchRemaining_def, hk_eq]
  have hq_eq (ω : Ω) : restrictedDist (minibatchRemaining I B ((k - 1) / B + 1)
      ((k - 1) % B + 1) ω) (q ((k - 1) / B + 1) ω) = flattenedBatchDist I q B k ω := by
    rw [flattenedBatchDist_def, minibatchRemaining_def, hk_eq]
  rw [hk_eq] at hstep; simp_rw [hI_eq, hq_eq, hrem_eq] at hstep; exact hstep

theorem IsMinibatchWoRSampling.to_isSequentialWoRSampling {N B T : ℕ} {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {𝒢 : Filtration ℕ mΩ} {P : Measure Ω}
    {I : ℕ → ℕ → Ω → Fin N} {q : ℕ → Ω → Fin N → ℝ}
    (hMB : IsMinibatchWoRSampling B T 𝒢 P I q) (hTB : T * B = N) :
    IsSequentialWoRSampling 𝒢 P (unflattenIndex B I) (flattenedBatchDist I q B) :=
  fun _ hk ↦ hMB.flat_step (hTB.symm ▸ hk)

section MinibatchWoRBridge

variable {N B T : ℕ} [NeZero N] {Ω : Type*} {mΩ : MeasurableSpace Ω} {𝒢 : Filtration ℕ mΩ}
  {P : Measure Ω} {I : ℕ → ℕ → Ω → Fin N} {q : ℕ → Ω → Fin N → ℝ}

private def mbExtIndex (B T : ℕ) (I : ℕ → ℕ → Ω → Fin N) (k : ℕ) (ω : Ω) : Fin N :=
  if hk0 : k = 0 then ⟨0, NeZero.pos N⟩
  else if hkTB : k ≤ T * B then unflattenIndex B I k ω
  else
    let S : Finset (Fin N) := Finset.univ \
      (Finset.univ : Finset (Fin (k - 1))).image (fun j ↦ mbExtIndex B T I (j.1 + 1) ω)
    if hS : S.Nonempty then S.min' hS else ⟨0, NeZero.pos N⟩
termination_by k
decreasing_by have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0; have hj := j.2; omega

private def mbExtDist (B T : ℕ) (I : ℕ → ℕ → Ω → Fin N) (q : ℕ → Ω → Fin N → ℝ) (k : ℕ)
    (ω : Ω) : Fin N → ℝ :=
  if k ≤ T * B then flattenedBatchDist I q B k ω
  else fun i ↦ if i = mbExtIndex B T I k ω then 1 else 0

omit [NeZero N] in
private lemma image_fin_eq_Ico (f : ℕ → Ω → Fin N) (k : ℕ) (ω : Ω) :
    (Finset.univ : Finset (Fin (k - 1))).image (fun j ↦ f (j.1 + 1) ω) =
      (Finset.Ico 1 k).image (fun r ↦ f r ω) := by
  ext i; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_Ico]
  exact ⟨fun ⟨j, hj⟩ ↦ ⟨j.1 + 1, ⟨Nat.succ_pos _, by omega⟩, hj⟩,
    fun ⟨r, hr, hri⟩ ↦ ⟨⟨r - 1, by omega⟩, by simpa [show r - 1 + 1 = r by omega] using hri⟩⟩

private lemma remainingIndices_nonempty_of_le (f : ℕ → Ω → Fin N) {k : ℕ} (hk : k ≤ N)
    (ω : Ω) : (remainingIndices f k ω).Nonempty := by
  have hN : 0 < N := NeZero.pos N
  have hcard : ((Finset.Ico 1 k).image (fun r ↦ f r ω)).card <
      (Finset.univ : Finset (Fin N)).card := by
    calc ((Finset.Ico 1 k).image (fun r ↦ f r ω)).card ≤ (Finset.Ico 1 k).card :=
          Finset.card_image_le
      _ = k - 1 := Nat.card_Ico 1 k
      _ < N := by omega
      _ = (Finset.univ : Finset (Fin N)).card := (Finset.card_fin N).symm
  obtain ⟨x, hx⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  exact ⟨x, Finset.mem_sdiff.mpr hx⟩

private lemma mbExtIndex_eq_of_le (B T : ℕ) (I : ℕ → ℕ → Ω → Fin N) {k : ℕ} (hk1 : 1 ≤ k)
    (hkTB : k ≤ T * B) (ω : Ω) : mbExtIndex B T I k ω = unflattenIndex B I k ω := by
  rw [mbExtIndex, dite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
    dite_eq_left_iff.mpr (fun h ↦ absurd hkTB h)]

private lemma remainingIndices_mbExtIndex_eq_of_le (B T : ℕ) (I : ℕ → ℕ → Ω → Fin N) {k : ℕ}
    (hkTB : k ≤ T * B) (ω : Ω) :
    remainingIndices (mbExtIndex B T I) k ω = remainingIndices (unflattenIndex B I) k ω := by
  rw [remainingIndices_def, remainingIndices_def]; congr 1
  exact Finset.image_congr fun r hr ↦ mbExtIndex_eq_of_le B T I (Finset.mem_Ico.mp hr).1
    ((Finset.mem_Ico.mp hr).2.le.trans hkTB) ω

private lemma mbExtDist_eq_of_le (B T : ℕ) (I : ℕ → ℕ → Ω → Fin N) (q : ℕ → Ω → Fin N → ℝ)
    {k : ℕ} (hkTB : k ≤ T * B) (ω : Ω) :
    mbExtDist B T I q k ω = flattenedBatchDist I q B k ω :=
  ite_eq_left_iff.mpr (fun h ↦ absurd hkTB h)

private lemma worObs_mbExt_eq (pop : AuditPopulation N) (B T : ℕ) (I : ℕ → ℕ → Ω → Fin N)
    (q : ℕ → Ω → Fin N → ℝ) {k : ℕ} (hk1 : 1 ≤ k) (hkTB : k ≤ T * B) :
    worObs pop (mbExtIndex B T I) (mbExtDist B T I q) k =
      worObs pop (unflattenIndex B I) (flattenedBatchDist I q B) k := by
  ext ω; rw [worObs_def, worObs_def, mbExtIndex_eq_of_le B T I hk1 hkTB,
    mbExtDist_eq_of_le B T I q hkTB]

private lemma worRemMean_mbExt_eq (pop : AuditPopulation N) (B T : ℕ) (I : ℕ → ℕ → Ω → Fin N)
    {k : ℕ} (hkTB : k ≤ T * B) (ω : Ω) (m : ℝ) :
    worRemMean pop (mbExtIndex B T I) k ω m = worRemMean pop (unflattenIndex B I) k ω m := by
  rw [worRemMean_def, worRemMean_def]; congr 1
  exact Finset.sum_congr rfl fun r hr ↦ by
    rw [mbExtIndex_eq_of_le B T I (Finset.mem_Ico.mp hr).1
      ((Finset.mem_Ico.mp hr).2.le.trans hkTB) ω]

private lemma measurable_fin_pi {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {α : Type*}
    [MeasurableSpace α] (f : Ω → Fin n → α) (hf : ∀ j, Measurable fun ω ↦ f ω j) :
    Measurable f := measurable_pi_iff.mpr hf

private lemma isSequentialWoRSampling_mbExt [IsProbabilityMeasure P]
    (hMB : IsMinibatchWoRSampling B T 𝒢 P I q) :
    IsSequentialWoRSampling 𝒢 P (mbExtIndex B T I) (mbExtDist B T I q) := by
  have hmeas : ∀ k, k ∈ Finset.Icc 1 N → Measurable[𝒢 k] (mbExtIndex B T I k) ∧
      (T * B < k → Measurable[𝒢 (k - 1)] (mbExtIndex B T I k)) := fun k ↦ by
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk
      by_cases hkTB : k ≤ T * B
      · have hflat := (hMB.flat_step (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1, hkTB⟩)).1
        exact ⟨(funext fun ω ↦ mbExtIndex_eq_of_le B T I (Finset.mem_Icc.mp hk).1 hkTB ω) ▸
          hflat, fun hlt ↦ (hlt.not_ge hkTB).elim⟩
      · have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        have hkN : k ≤ N := (Finset.mem_Icc.mp hk).2
        let pre : Ω → (Fin (k - 1) → Fin N) := fun ω j ↦ mbExtIndex B T I (j.1 + 1) ω
        have hpre : Measurable[𝒢 (k - 1)] pre :=
          @measurable_fin_pi Ω (𝒢 (k - 1)) (k - 1) (Fin N) _ pre fun j ↦
            ((ih (j.1 + 1) (by omega) (Finset.mem_Icc.mpr ⟨Nat.succ_pos _, by omega⟩)).1).mono
              (𝒢.mono (by omega)) le_rfl
        let g : (Fin (k - 1) → Fin N) → Fin N := fun p ↦
          let S : Finset (Fin N) := Finset.univ \ Finset.univ.image p
          if hS : S.Nonempty then S.min' hS else ⟨0, NeZero.pos N⟩
        have hcomp : mbExtIndex B T I k = g ∘ pre := by
          ext ω; rw [mbExtIndex, dite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
            dite_eq_right_iff.mpr (fun h ↦ absurd h hkTB)]; rfl
        have hmk1 : Measurable[𝒢 (k - 1)] (mbExtIndex B T I k) :=
          hcomp ▸ (measurable_of_finite g).comp hpre
        exact ⟨hmk1.mono (𝒢.mono (Nat.sub_le k 1)) le_rfl, fun _ ↦ hmk1⟩
  intro k hk
  by_cases hkTB : k ≤ T * B
  · have hstep := hMB.flat_step (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1, hkTB⟩)
    have hI_eq : mbExtIndex B T I k = unflattenIndex B I k :=
      funext fun ω ↦ mbExtIndex_eq_of_le B T I (Finset.mem_Icc.mp hk).1 hkTB ω
    have hq_eq : mbExtDist B T I q k = flattenedBatchDist I q B k :=
      funext fun ω ↦ mbExtDist_eq_of_le B T I q hkTB ω
    simp_rw [hI_eq, remainingIndices_mbExtIndex_eq_of_le B T I hkTB, hq_eq]; exact hstep
  · have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1; have hkN : k ≤ N := (Finset.mem_Icc.mp hk).2
    have hmk1 : Measurable[𝒢 (k - 1)] (mbExtIndex B T I k) := (hmeas k hk).2 (by omega)
    have hq_eq (i : Fin N) : (fun ω ↦ mbExtDist B T I q k ω i) =
        {ω | mbExtIndex B T I k ω = i}.indicator (fun _ ↦ (1 : ℝ)) := by
      ext ω; by_cases h : mbExtIndex B T I k ω = i
      · simp [mbExtDist, hkTB, h]
      · simp [mbExtDist, hkTB, h, Ne.symm h]
    refine ⟨(hmeas k hk).1, fun i ↦ ?_, fun ω ↦ ?_, fun i ↦ ?_⟩
    · rw [hq_eq i]; exact stronglyMeasurable_const.indicator (hmk1 (MeasurableSet.singleton i))
    · have hS := remainingIndices_nonempty_of_le (mbExtIndex B T I) hkN ω
      have hmem : mbExtIndex B T I k ω ∈ remainingIndices (mbExtIndex B T I) k ω := by
        rw [mbExtIndex, dite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
          dite_eq_right_iff.mpr (fun h ↦ absurd h hkTB)]
        dsimp only
        have hS' : (Finset.univ \ (Finset.univ : Finset (Fin (k - 1))).image
            (fun j ↦ mbExtIndex B T I (j.1 + 1) ω)).Nonempty := by
          simpa only [remainingIndices_def, image_fin_eq_Ico] using hS
        split_ifs
        rw [remainingIndices_def, ← image_fin_eq_Ico]; exact Finset.min'_mem _ hS'
      refine ⟨fun i ↦ ?_, fun i hi ↦ ?_, ?_⟩
      · dsimp only [mbExtDist]; simp only [hkTB, ↓reduceIte]
        split_ifs
        · exact zero_le_one
        · exact le_rfl
      · have hne : i ≠ mbExtIndex B T I k ω := fun heq ↦ hi (heq ▸ hmem)
        simp [mbExtDist, hkTB, hne]
      · simp only [mbExtDist, hkTB, ↓reduceIte, Finset.sum_ite_eq', hmem]
    · have hind_sm : StronglyMeasurable[𝒢 (k - 1)]
          ({ω | mbExtIndex B T I k ω = i}.indicator (fun _ ↦ (1 : ℝ))) :=
        stronglyMeasurable_const.indicator (hmk1 (MeasurableSet.singleton i))
      have hind_int : Integrable ({ω | mbExtIndex B T I k ω = i}.indicator (fun _ ↦ (1 : ℝ))) P :=
        Integrable.of_bound (hind_sm.mono (𝒢.le (k - 1))).aestronglyMeasurable 1
          (Eventually.of_forall fun ω ↦ by by_cases h : mbExtIndex B T I k ω = i <;> simp [h])
      rw [condExp_of_stronglyMeasurable (𝒢.le (k - 1)) hind_sm hind_int, ← hq_eq i]

private lemma condExp_mbExt_dev_eq [IsProbabilityMeasure P]
    (hMB : IsMinibatchWoRSampling B T 𝒢 P I q) (pop : AuditPopulation N) {t j : ℕ}
    (ht : t ∈ Finset.Icc 1 T) (hj : j ∈ Finset.Icc 1 B)
    (hsupp : ∀ᵐ ω ∂P, ∀ i ∈ minibatchRemaining I B t j ω,
      pop.weight i * pop.f i ≠ 0 → restrictedDist (minibatchRemaining I B t j ω) (q t ω) i ≠ 0) :
    let k := flatBatchIdx B t j
    P[fun ω ↦ worStepEst pop (mbExtIndex B T I) (mbExtDist B T I q) k ω -
        pop.mStar | 𝒢 (k - 1)] =ᵐ[P] 0 := by
  intro k
  have hk1 : 1 ≤ k := flatBatchIdx_pos (Finset.mem_Icc.mp hj).1
  have hkTB : k ≤ T * B :=
    flatBatchIdx_le (Finset.mem_Icc.mp ht).1 (Finset.mem_Icc.mp ht).2 (Finset.mem_Icc.mp hj).2
  have hkN : k ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨hk1, hkTB.trans hMB.2.1⟩
  have hExt := isSequentialWoRSampling_mbExt hMB
  have hsupp_ext : ∀ᵐ ω ∂P, ∀ i ∈ remainingIndices (mbExtIndex B T I) k ω,
      pop.weight i * pop.f i ≠ 0 → mbExtDist B T I q k ω i ≠ 0 := by
    filter_upwards [hsupp] with ω hω i hi hmul
    rw [remainingIndices_mbExtIndex_eq_of_le B T I hkTB] at hi
    rw [mbExtDist_eq_of_le B T I q hkTB, flattenedBatchDist_flatBatchIdx I q B
      (Finset.mem_Icc.mp ht).1 (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2]
    exact hω i hi hmul
  have hsub := condExp_sub (integrable_worStepEst (pop := pop) hExt hkN)
    (integrable_const pop.mStar) (𝒢 (k - 1))
  filter_upwards [hsub, condExp_worStepEst_eq hExt hkN hsupp_ext] with ω hs hc
  have hs' : P[fun ω' ↦ worStepEst pop (mbExtIndex B T I) (mbExtDist B T I q) k ω' -
      pop.mStar | 𝒢 (k - 1)] ω =
      P[worStepEst pop (mbExtIndex B T I) (mbExtDist B T I q) k | 𝒢 (k - 1)] ω -
        P[fun _ ↦ pop.mStar | 𝒢 (k - 1)] ω := hs
  rw [hs', hc, condExp_const (𝒢.le (k - 1)) pop.mStar, sub_self]; rfl

end MinibatchWoRBridge

/-! ### 2. Minibatch wealth process, test martingales, and confidence sequences -/

/-- Minibatch betting wealth process, frozen for `t ≥ T`. -/
def minibatchWealth {N : ℕ} {Ω : Type*} (pop : AuditPopulation N) (B T : ℕ)
    (I : ℕ → ℕ → Ω → Fin N) (q : ℕ → Ω → Fin N → ℝ) (bet : ℕ → ℕ → Ω → ℝ) (m : ℝ) :
    ℕ → Ω → ℝ
  | 0, _ => 1
  | t + 1, ω =>
    if t < T then
      minibatchWealth pop B T I q bet m t ω *
        (1 + (1 / (B : ℝ)) * ∑ j ∈ Finset.Icc 1 B, bet (t + 1) j ω *
          (worObs pop (unflattenIndex B I) (flattenedBatchDist I q B)
              (flatBatchIdx B (t + 1) j) ω -
            worRemMean pop (unflattenIndex B I) (flatBatchIdx B (t + 1) j) ω m))
    else minibatchWealth pop B T I q bet m t ω

@[simp, grind =]
lemma minibatchWealth_zero {N : ℕ} {Ω : Type*} (pop : AuditPopulation N) (B T : ℕ)
    (I : ℕ → ℕ → Ω → Fin N) (q : ℕ → Ω → Fin N → ℝ) (bet : ℕ → ℕ → Ω → ℝ) (m : ℝ) (ω : Ω) :
    minibatchWealth pop B T I q bet m 0 ω = 1 := rfl

lemma minibatchWealth_succ {N : ℕ} {Ω : Type*} (pop : AuditPopulation N) (B T : ℕ)
    (I : ℕ → ℕ → Ω → Fin N) (q : ℕ → Ω → Fin N → ℝ) (bet : ℕ → ℕ → Ω → ℝ) (m : ℝ)
    (t : ℕ) (ω : Ω) :
    minibatchWealth pop B T I q bet m (t + 1) ω =
      if t < T then minibatchWealth pop B T I q bet m t ω *
        (1 + (1 / (B : ℝ)) * ∑ j ∈ Finset.Icc 1 B, bet (t + 1) j ω *
          (worObs pop (unflattenIndex B I) (flattenedBatchDist I q B)
              (flatBatchIdx B (t + 1) j) ω -
            worRemMean pop (unflattenIndex B I) (flatBatchIdx B (t + 1) j) ω m))
      else minibatchWealth pop B T I q bet m t ω := rfl

theorem minibatchWealth_succ_of_le {N : ℕ} {Ω : Type*} (pop : AuditPopulation N) (B T : ℕ)
    (I : ℕ → ℕ → Ω → Fin N) (q : ℕ → Ω → Fin N → ℝ) (bet : ℕ → ℕ → Ω → ℝ) (m : ℝ)
    {t : ℕ} (ht : t + 1 ≤ T) (ω : Ω) :
    minibatchWealth pop B T I q bet m (t + 1) ω =
      minibatchWealth pop B T I q bet m t ω *
        (1 + (1 / (B : ℝ)) * ∑ j ∈ Finset.Icc 1 B, bet (t + 1) j ω *
          (worObs pop (unflattenIndex B I) (flattenedBatchDist I q B)
              (flatBatchIdx B (t + 1) j) ω -
            worRemMean pop (unflattenIndex B I) (flatBatchIdx B (t + 1) j) ω m)) := by
  rw [minibatchWealth_succ, ite_eq_left_iff.mpr fun h ↦ by omega]

theorem minibatchWealth_eq_of_ge {N : ℕ} {Ω : Type*} (pop : AuditPopulation N) (B T : ℕ)
    (I : ℕ → ℕ → Ω → Fin N) (q : ℕ → Ω → Fin N → ℝ) (bet : ℕ → ℕ → Ω → ℝ) (m : ℝ)
    {t : ℕ} (ht : T ≤ t) (ω : Ω) :
    minibatchWealth pop B T I q bet m t ω = minibatchWealth pop B T I q bet m T ω := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
  induction k with | zero => simp | succ k ih =>
    rw [← add_assoc, minibatchWealth_succ, ite_eq_right_iff.mpr fun h ↦ by omega,
      ih (Nat.le_add_right T k)]

/-- **Batch-size `B = 1` reduction**: when `B = 1` and `T = N`, `minibatchWealth` coincides
everywhere with `worWealth`. -/
theorem minibatchWealth_batch_one_eq {N : ℕ} {Ω : Type*} (pop : AuditPopulation N)
    (I_seq : ℕ → Ω → Fin N) (q_seq : ℕ → Ω → Fin N → ℝ) (bet_seq : ℕ → Ω → ℝ) (m : ℝ)
    (hq : ∀ t ∈ Finset.Icc 1 N, ∀ ω, IsRemainingDist (remainingIndices I_seq t ω) (q_seq t ω))
    (t : ℕ) (ω : Ω) :
    minibatchWealth pop 1 N (fun k _ ↦ I_seq k) q_seq (fun k _ ↦ bet_seq k) m t ω =
      worWealth pop I_seq q_seq bet_seq m t ω := by
  induction t with | zero => simp | succ t ih =>
    rw [minibatchWealth_succ, worWealth_succ]
    by_cases ht : t < N
    · have hI_eq : unflattenIndex 1 (fun r _ ↦ I_seq r) (t + 1) ω = I_seq (t + 1) ω :=
        unflattenIndex_batch_one _ (Nat.succ_pos t) ω
      have hrem_eq (k : ℕ) : remainingIndices (unflattenIndex 1 (fun r _ ↦ I_seq r)) k ω =
          remainingIndices I_seq k ω := by
        rw [remainingIndices_def, remainingIndices_def]; congr 1
        exact Finset.image_congr fun r hr ↦ unflattenIndex_batch_one _ (Finset.mem_Ico.mp hr).1 ω
      have hwrm : worRemMean pop (unflattenIndex 1 (fun r _ ↦ I_seq r)) (t + 1) ω m =
          worRemMean pop I_seq (t + 1) ω m := by
        rw [worRemMean_def, worRemMean_def]; congr 1
        exact Finset.sum_congr rfl fun r hr ↦ by
          rw [unflattenIndex_batch_one _ (Finset.mem_Ico.mp hr).1 ω]
      have hq_eq : flattenedBatchDist (fun r _ ↦ I_seq r) q_seq 1 (t + 1) ω =
          q_seq (t + 1) ω := by
        rw [flattenedBatchDist_def, hrem_eq, Nat.add_sub_cancel, Nat.div_one]
        exact restrictedDist_eq_self (hq (t + 1) (Finset.mem_Icc.mpr ⟨Nat.succ_pos t, ht⟩) ω)
      simp only [ht, ↓reduceIte, ih, Nat.cast_one, div_one, one_mul, Finset.Icc_self,
        Finset.sum_singleton, flatBatchIdx_batch_one (Nat.succ_pos t)]
      rw [worObs_def, worObs_def, hI_eq, hwrm, hq_eq]
    · simp only [ht, ↓reduceIte, ih]

private lemma flat_obs_sub_rem_stronglyMeasurable {N B T : ℕ} {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {𝒢 : Filtration ℕ mΩ} {P : Measure Ω} {pop : AuditPopulation N}
    {I : ℕ → ℕ → Ω → Fin N} {q : ℕ → Ω → Fin N → ℝ}
    (hMB : IsMinibatchWoRSampling B T 𝒢 P I q) {k : ℕ} (hk : k ∈ Finset.Icc 1 (T * B))
    (m : ℝ) :
    StronglyMeasurable[𝒢 k] (fun ω ↦
      worObs pop (unflattenIndex B I) (flattenedBatchDist I q B) k ω -
        worRemMean pop (unflattenIndex B I) k ω m) := by
  have hstep := hMB.flat_step hk
  have hobs_eq : worObs pop (unflattenIndex B I) (flattenedBatchDist I q B) k = fun ω ↦
      ∑ i : Fin N, {ω' | unflattenIndex B I k ω' = i}.indicator (fun _ ↦ (1 : ℝ)) ω *
        ((pop.f i * pop.weight i) / flattenedBatchDist I q B k ω i) := by
    ext ω; rw [worObs_def, stepObs_def, Finset.sum_eq_single (unflattenIndex B I k ω)]
    · rw [Set.indicator_of_mem rfl, one_mul]; ring
    · intro i _ hi; simp [hi.symm]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hobs_sm : StronglyMeasurable[𝒢 k]
      (worObs pop (unflattenIndex B I) (flattenedBatchDist I q B) k) := by
    rw [hobs_eq]
    refine Finset.stronglyMeasurable_fun_sum _ fun i _ ↦ ?_
    exact (stronglyMeasurable_const.indicator (hstep.1 (MeasurableSet.singleton i))).mul
      (stronglyMeasurable_const.div ((hstep.2.1 i).mono (𝒢.mono (Nat.sub_le k 1))))
  have hwrm_sm : StronglyMeasurable[𝒢 (k - 1)]
      (fun ω ↦ worRemMean pop (unflattenIndex B I) k ω m) := by
    refine stronglyMeasurable_const.sub (Finset.stronglyMeasurable_fun_sum _ fun r hr ↦ ?_)
    have hrTB : r ∈ Finset.Icc 1 (T * B) := Finset.mem_Icc.mpr
      ⟨(Finset.mem_Ico.mp hr).1, (Finset.mem_Ico.mp hr).2.le.trans (Finset.mem_Icc.mp hk).2⟩
    have hIr : Measurable[𝒢 (k - 1)] (unflattenIndex B I r) :=
      (hMB.flat_step hrTB).1.mono (𝒢.mono (Nat.le_pred_of_lt (Finset.mem_Ico.mp hr).2)) le_rfl
    exact ((measurable_of_finite fun x : Fin N ↦ pop.weight x * pop.f x).comp
      hIr).stronglyMeasurable
  exact hobs_sm.sub (hwrm_sm.mono (𝒢.mono (Nat.sub_le k 1)))

/-- Strong adaptedness of `minibatchWealth` with respect to `minibatchBatchFiltration 𝒢 B`. -/
theorem stronglyAdapted_minibatchWealth {N B T : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {𝒢 : Filtration ℕ mΩ} {P : Measure Ω} {pop : AuditPopulation N}
    {I : ℕ → ℕ → Ω → Fin N} {q : ℕ → Ω → Fin N → ℝ} {bet : ℕ → ℕ → Ω → ℝ} {m : ℝ}
    (hMB : IsMinibatchWoRSampling B T 𝒢 P I q)
    (hbet : ∀ t ∈ Finset.Icc 1 T, ∀ j ∈ Finset.Icc 1 B,
      StronglyMeasurable[𝒢 (flatBatchIdx B t j - 1)] (bet t j)) :
    StronglyAdapted (minibatchBatchFiltration 𝒢 B) (minibatchWealth pop B T I q bet m) := by
  intro t; induction t with
  | zero => exact stronglyMeasurable_const
  | succ t ih =>
    by_cases ht : t < T
    · have ht1 : t + 1 ∈ Finset.Icc 1 T := Finset.mem_Icc.mpr ⟨Nat.succ_pos t, ht⟩
      have hfac_m : StronglyMeasurable[minibatchBatchFiltration 𝒢 B (t + 1)] (fun ω ↦
          1 + (1 / (B : ℝ)) * ∑ j ∈ Finset.Icc 1 B, bet (t + 1) j ω *
            (worObs pop (unflattenIndex B I) (flattenedBatchDist I q B)
                (flatBatchIdx B (t + 1) j) ω -
              worRemMean pop (unflattenIndex B I) (flatBatchIdx B (t + 1) j) ω m)) := by
        refine stronglyMeasurable_const.add (stronglyMeasurable_const.mul
          (Finset.stronglyMeasurable_fun_sum _ fun j hj ↦ ?_))
        have hle : flatBatchIdx B (t + 1) j ≤ (t + 1) * B :=
          flatBatchIdx_le (Nat.succ_pos t) le_rfl (Finset.mem_Icc.mp hj).2
        exact ((hbet (t + 1) ht1 j hj).mono (𝒢.mono ((Nat.sub_le _ 1).trans hle))).mul
          ((flat_obs_sub_rem_stronglyMeasurable hMB (flatBatchIdx_mem_Icc ht1 hj) m).mono
            (𝒢.mono hle))
      have heq : minibatchWealth pop B T I q bet m (t + 1) = fun ω ↦
          minibatchWealth pop B T I q bet m t ω * (1 + (1 / (B : ℝ)) * ∑ j ∈ Finset.Icc 1 B,
            bet (t + 1) j ω * (worObs pop (unflattenIndex B I) (flattenedBatchDist I q B)
                (flatBatchIdx B (t + 1) j) ω -
              worRemMean pop (unflattenIndex B I) (flatBatchIdx B (t + 1) j) ω m)) :=
        funext fun ω ↦ by rw [minibatchWealth_succ, ite_eq_left_iff.mpr fun h ↦ absurd ht h]
      rw [heq]; exact (ih.mono ((minibatchBatchFiltration 𝒢 B).mono t.le_succ)).mul hfac_m
    · have heq : minibatchWealth pop B T I q bet m (t + 1) =
          minibatchWealth pop B T I q bet m t :=
        funext fun ω ↦ by rw [minibatchWealth_succ, ite_eq_right_iff.mpr fun h ↦ absurd h ht]
      rw [heq]; exact ih.mono ((minibatchBatchFiltration 𝒢 B).mono t.le_succ)

theorem ae_nonneg_minibatchWealth_of_batch {N B T : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {pop : AuditPopulation N} {I : ℕ → ℕ → Ω → Fin N}
    {q : ℕ → Ω → Fin N → ℝ} {bet : ℕ → ℕ → Ω → ℝ} {m : ℝ}
    (hfac : ∀ t ∈ Finset.Icc 1 T, 0 ≤ᵐ[P] fun ω ↦ 1 + (1 / (B : ℝ)) * ∑ j ∈ Finset.Icc 1 B,
      bet t j ω * (worObs pop (unflattenIndex B I) (flattenedBatchDist I q B)
          (flatBatchIdx B t j) ω -
        worRemMean pop (unflattenIndex B I) (flatBatchIdx B t j) ω m)) (t : ℕ) :
    0 ≤ᵐ[P] minibatchWealth pop B T I q bet m t := by
  induction t with
  | zero => exact Eventually.of_forall fun _ ↦ zero_le_one
  | succ t ih =>
    by_cases ht : t < T
    · filter_upwards [ih, hfac (t + 1) (Finset.mem_Icc.mpr ⟨Nat.succ_pos t, ht⟩)]
        with ω h1 h2
      rw [minibatchWealth_succ, ite_eq_left_iff.mpr fun h ↦ absurd ht h]; exact mul_nonneg h1 h2
    · filter_upwards [ih] with ω h1
      rw [minibatchWealth_succ, ite_eq_right_iff.mpr fun h ↦ absurd h ht]; exact h1

theorem ae_nonneg_minibatchWealth_of_factors {N B T : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {pop : AuditPopulation N} {I : ℕ → ℕ → Ω → Fin N}
    {q : ℕ → Ω → Fin N → ℝ} {bet : ℕ → ℕ → Ω → ℝ} {m : ℝ} (hB : 1 ≤ B)
    (hfac : ∀ t ∈ Finset.Icc 1 T, ∀ j ∈ Finset.Icc 1 B, 0 ≤ᵐ[P] fun ω ↦
      1 + bet t j ω * (worObs pop (unflattenIndex B I) (flattenedBatchDist I q B)
          (flatBatchIdx B t j) ω -
        worRemMean pop (unflattenIndex B I) (flatBatchIdx B t j) ω m)) (t : ℕ) :
    0 ≤ᵐ[P] minibatchWealth pop B T I q bet m t := by
  refine ae_nonneg_minibatchWealth_of_batch (fun s hs ↦ ?_) t
  filter_upwards [ae_all_iff.mpr fun j : Finset.Icc 1 B ↦ hfac s hs j.1 j.2] with ω hω
  have hBpos : (0 : ℝ) < B := Nat.cast_pos.mpr hB
  have hsum1 : ∑ _j ∈ Finset.Icc 1 B, (1 : ℝ) = B := by
    rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
  have heq : (1 / (B : ℝ)) * ∑ j ∈ Finset.Icc 1 B, (1 + bet s j ω *
      (worObs pop (unflattenIndex B I) (flattenedBatchDist I q B) (flatBatchIdx B s j) ω -
        worRemMean pop (unflattenIndex B I) (flatBatchIdx B s j) ω m)) =
      1 + (1 / (B : ℝ)) * ∑ j ∈ Finset.Icc 1 B, bet s j ω *
        (worObs pop (unflattenIndex B I) (flattenedBatchDist I q B) (flatBatchIdx B s j) ω -
          worRemMean pop (unflattenIndex B I) (flatBatchIdx B s j) ω m) := by
    rw [Finset.sum_add_distrib, hsum1, mul_add, one_div_mul_cancel hBpos.ne']
  exact heq ▸ mul_nonneg (by positivity) (Finset.sum_nonneg fun j hj ↦ hω ⟨j, hj⟩)

private lemma lintegral_ofReal_trunc_iSup {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {W lam F : Ω → ℝ} (hW : StronglyMeasurable[m] W) (hlam : StronglyMeasurable[m] lam)
    (hF : StronglyMeasurable[mΩ] F) {s : Set Ω} (hs : MeasurableSet[m] s) :
    ∫⁻ ω, ENNReal.ofReal (s.indicator F ω) ∂P =
      ⨆ k : ℕ, ∫⁻ ω,
        ENNReal.ofReal ((s ∩ {x | |W x| ≤ k ∧ |lam x| ≤ k}).indicator F ω) ∂P := by
  let A : ℕ → Set Ω := fun k ↦ s ∩ {x | |W x| ≤ k ∧ |lam x| ≤ k}
  have hA_m (k : ℕ) : MeasurableSet[m] (A k) :=
    hs.inter ((measurableSet_le hW.norm.measurable measurable_const).inter
      (measurableSet_le hlam.norm.measurable measurable_const))
  have hmeas (k : ℕ) : Measurable[mΩ] fun ω ↦ ENNReal.ofReal ((A k).indicator F ω) :=
    (hF.indicator (hm (A k) (hA_m k))).measurable.ennreal_ofReal
  have hmono : Monotone fun (k : ℕ) ω ↦ ENNReal.ofReal ((A k).indicator F ω) := by
    intro i j hij ω
    have hsub : A i ⊆ A j := fun x hx ↦
      ⟨hx.1, hx.2.1.trans (Nat.cast_le.2 hij), hx.2.2.trans (Nat.cast_le.2 hij)⟩
    by_cases hxi : ω ∈ A i
    · exact ENNReal.ofReal_le_ofReal
        (by rw [Set.indicator_of_mem hxi, Set.indicator_of_mem (hsub hxi)])
    · dsimp only; rw [Set.indicator_of_notMem hxi, ENNReal.ofReal_zero]; exact bot_le
  have hsup : (fun ω ↦ ENNReal.ofReal (s.indicator F ω)) =
      fun ω ↦ ⨆ k : ℕ, ENNReal.ofReal ((A k).indicator F ω) := by
    ext ω; by_cases hω : ω ∈ s
    · obtain ⟨k₀, hk₀⟩ := exists_nat_ge (max |W ω| |lam ω|)
      have hmem₀ : ω ∈ A k₀ := ⟨hω, (le_max_left _ _).trans hk₀, (le_max_right _ _).trans hk₀⟩
      rw [Set.indicator_of_mem hω]
      refine le_antisymm (Set.indicator_of_mem hmem₀ F ▸
        le_iSup (fun k : ℕ ↦ ENNReal.ofReal ((A k).indicator F ω)) k₀) (iSup_le fun k ↦ ?_)
      by_cases hxk : ω ∈ A k
      · rw [Set.indicator_of_mem hxk]
      · rw [Set.indicator_of_notMem hxk, ENNReal.ofReal_zero]; exact bot_le
    · simp [hω, show ∀ k, ω ∉ A k from fun _ hk ↦ hω hk.1]
  rw [hsup, lintegral_iSup hmeas hmono]

private lemma minibatch_substep_step {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {W lam X : Ω → ℝ} (hW_m : StronglyMeasurable[m] W) (hW_int : Integrable W P)
    (hW_nn : 0 ≤ᵐ[P] W) (hlam_m : StronglyMeasurable[m] lam)
    (hX_m : StronglyMeasurable[mΩ] X) (hX_int : Integrable X P)
    (hfac_nn : 0 ≤ᵐ[P] fun ω ↦ 1 + lam ω * X ω) (hce : P[X | m] =ᵐ[P] 0) :
    let W' : Ω → ℝ := fun ω ↦ W ω * (1 + lam ω * X ω)
    Integrable W' P ∧ ∀ s : Set Ω, MeasurableSet[m] s → ∫ ω in s, W' ω ∂P = ∫ ω in s, W ω ∂P := by
  intro W'
  have hW'_m : StronglyMeasurable[mΩ] W' :=
    (hW_m.mono hm).mul (stronglyMeasurable_const.add ((hlam_m.mono hm).mul hX_m))
  have hW'_nn : 0 ≤ᵐ[P] W' := by
    filter_upwards [hW_nn, hfac_nn] with ω h1 h2 using mul_nonneg h1 h2
  have hnn_ind {G : Ω → ℝ} (hG : 0 ≤ᵐ[P] G) (S : Set Ω) : 0 ≤ᵐ[P] S.indicator G := by
    filter_upwards [hG] with ω hω using Set.indicator_nonneg (fun _ _ ↦ hω) ω
  have hA_m (k : ℕ) {s : Set Ω} (hs : MeasurableSet[m] s) :
      MeasurableSet[m] (s ∩ {x | |W x| ≤ k ∧ |lam x| ≤ k}) :=
    hs.inter ((measurableSet_le hW_m.norm.measurable measurable_const).inter
      (measurableSet_le hlam_m.norm.measurable measurable_const))
  have htrunc (k : ℕ) {s : Set Ω} (hs : MeasurableSet[m] s) :
      let A := s ∩ {x | |W x| ≤ k ∧ |lam x| ≤ k}
      Integrable (A.indicator W') P ∧ ∫ ω, A.indicator W' ω ∂P = ∫ ω, A.indicator W ω ∂P := by
    intro A; let g : Ω → ℝ := A.indicator (W * lam)
    have hg_m : StronglyMeasurable[m] g := (hW_m.mul hlam_m).indicator (hA_m k hs)
    have hgX_int : Integrable (g * X) P := by
      refine (hX_int.norm.const_mul ((k : ℝ) * k)).mono'
        ((hg_m.mono hm).aestronglyMeasurable.mul hX_int.aestronglyMeasurable)
        (Eventually.of_forall fun ω ↦ ?_)
      simp only [Pi.mul_apply, norm_mul]; refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      by_cases hω : ω ∈ A
      · simp only [g, Set.indicator_of_mem hω, Pi.mul_apply, Real.norm_eq_abs, abs_mul]
        exact mul_le_mul hω.2.1 hω.2.2 (abs_nonneg _) (Nat.cast_nonneg k)
      · simp only [g, Set.indicator_of_notMem hω, norm_zero]; positivity
    have hdecomp : ∀ ω, A.indicator W' ω = A.indicator W ω + (g * X) ω := fun ω ↦ by
      by_cases hω : ω ∈ A
      · simp only [A, W', g, Set.indicator_of_mem hω, Pi.mul_apply]; ring
      · simp [g, hω]
    refine ⟨funext hdecomp ▸ (hW_int.indicator (hm A (hA_m k hs))).add hgX_int, ?_⟩
    simp_rw [hdecomp]
    rw [integral_add (hW_int.indicator (hm A (hA_m k hs))) hgX_int,
      ← integral_condExp hm (f := g * X)]
    have hae0 : P[g * X | m] =ᵐ[P] 0 := by
      filter_upwards [condExp_mul_of_stronglyMeasurable_left hg_m hgX_int hX_int, hce]
        with ω h1 h2
      simp only [Pi.mul_apply, Pi.zero_apply] at h1 h2 ⊢; rw [h1, h2, mul_zero]
    rw [integral_congr_ae hae0]; simp only [Pi.zero_apply, integral_zero, add_zero]
  have hl_eq {s : Set Ω} (hs : MeasurableSet[m] s) :
      ∫⁻ ω, ENNReal.ofReal (s.indicator W' ω) ∂P = ∫⁻ ω, ENNReal.ofReal (s.indicator W ω) ∂P := by
    rw [lintegral_ofReal_trunc_iSup hm hW_m hlam_m hW'_m hs,
      lintegral_ofReal_trunc_iSup hm hW_m hlam_m (hW_m.mono hm) hs]
    congr 1 with k; obtain ⟨hk_int, hk_eq⟩ := htrunc k hs
    rw [← ofReal_integral_eq_lintegral_ofReal hk_int (hnn_ind hW'_nn _),
      ← ofReal_integral_eq_lintegral_ofReal (hW_int.indicator (hm _ (hA_m k hs)))
        (hnn_ind hW_nn _), hk_eq]
  have hW'_int : Integrable W' P := by
    refine ⟨hW'_m.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hW'_nn).mpr ?_⟩
    have hl := hl_eq MeasurableSet.univ; simp only [Set.indicator_univ] at hl
    rw [hl, ← ofReal_integral_eq_lintegral_ofReal hW_int hW_nn]; exact ENNReal.ofReal_lt_top
  refine ⟨hW'_int, fun s hs ↦ ?_⟩
  have hreal := congrArg ENNReal.toReal (hl_eq hs)
  rwa [← ofReal_integral_eq_lintegral_ofReal (hW'_int.indicator (hm s hs)) (hnn_ind hW'_nn s),
    ← ofReal_integral_eq_lintegral_ofReal (hW_int.indicator (hm s hs)) (hnn_ind hW_nn s),
    ENNReal.toReal_ofReal (integral_nonneg_of_ae (hnn_ind hW'_nn s)),
    ENNReal.toReal_ofReal (integral_nonneg_of_ae (hnn_ind hW_nn s)),
    integral_indicator (hm s hs), integral_indicator (hm s hs)] at hreal

private lemma isTestMartingale_of_batch_step {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P] {W : ℕ → Ω → ℝ}
    (hadp : StronglyAdapted ℱ W) (h0 : W 0 = 1) (hnn : ∀ t, 0 ≤ᵐ[P] W t)
    (hstep : ∀ t, Integrable (W t) P → Integrable (W (t + 1)) P ∧
      ∀ s : Set Ω, MeasurableSet[ℱ t] s → ∫ ω in s, W (t + 1) ω ∂P = ∫ ω in s, W t ω ∂P) :
    IsTestMartingale W ℱ P := by
  have hint : ∀ t, Integrable (W t) P := fun t ↦ by
    induction t with | zero => exact h0 ▸ integrable_const 1 | succ t ih => exact (hstep t ih).1
  exact ⟨martingale_of_setIntegral_eq_succ hadp hint
    fun t s hs ↦ ((hstep t (hint t)).2 s hs).symm, hnn, by simp [h0]⟩

/-- **Minibatch test-martingale theorem (zero integrability assumptions)**: when every single-step
factor `1 + bet t j * (Z_{t,j} - μ_{t,j}(m*))` is `P`-a.e. nonnegative, `minibatchWealth` at
`m = pop.mStar` is a test martingale with respect to `minibatchBatchFiltration 𝒢 B`. -/
theorem isTestMartingale_minibatchWealth {N B T : ℕ} [NeZero N] {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {𝒢 : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {pop : AuditPopulation N} {I : ℕ → ℕ → Ω → Fin N} {q : ℕ → Ω → Fin N → ℝ}
    {bet : ℕ → ℕ → Ω → ℝ} (hMB : IsMinibatchWoRSampling B T 𝒢 P I q)
    (hsupp : ∀ t ∈ Finset.Icc 1 T, ∀ j ∈ Finset.Icc 1 B,
      ∀ᵐ ω ∂P, ∀ i ∈ minibatchRemaining I B t j ω,
        pop.weight i * pop.f i ≠ 0 → restrictedDist (minibatchRemaining I B t j ω) (q t ω) i ≠ 0)
    (hbet_meas : ∀ t ∈ Finset.Icc 1 T, ∀ j ∈ Finset.Icc 1 B,
      StronglyMeasurable[𝒢 (flatBatchIdx B t j - 1)] (bet t j))
    (hbet_fac : ∀ t ∈ Finset.Icc 1 T, ∀ j ∈ Finset.Icc 1 B, 0 ≤ᵐ[P] fun ω ↦
      1 + bet t j ω * (worObs pop (unflattenIndex B I) (flattenedBatchDist I q B)
          (flatBatchIdx B t j) ω -
        worRemMean pop (unflattenIndex B I) (flatBatchIdx B t j) ω pop.mStar)) :
    IsTestMartingale (minibatchWealth pop B T I q bet pop.mStar)
      (minibatchBatchFiltration 𝒢 B) P := by
  let W := minibatchWealth pop B T I q bet pop.mStar
  let ℱ := minibatchBatchFiltration 𝒢 B
  have hExt := isSequentialWoRSampling_mbExt hMB
  have hadp := stronglyAdapted_minibatchWealth (pop := pop) (m := pop.mStar) hMB hbet_meas
  have hnn : ∀ t, 0 ≤ᵐ[P] W t := ae_nonneg_minibatchWealth_of_factors hMB.1 hbet_fac
  refine isTestMartingale_of_batch_step hadp rfl hnn fun t hW_int ↦ ?_
  by_cases ht : t < T
  · have ht1 : t + 1 ∈ Finset.Icc 1 T := Finset.mem_Icc.mpr ⟨Nat.succ_pos t, ht⟩
    let Y : ℕ → Ω → ℝ := fun j ω ↦ W t ω * (1 + bet (t + 1) j ω *
      (worObs pop (unflattenIndex B I) (flattenedBatchDist I q B)
          (flatBatchIdx B (t + 1) j) ω -
        worRemMean pop (unflattenIndex B I) (flatBatchIdx B (t + 1) j) ω pop.mStar))
    have hY_prop (j : ℕ) (hj : j ∈ Finset.Icc 1 B) :
        Integrable (Y j) P ∧
          ∀ s : Set Ω, MeasurableSet[ℱ t] s → ∫ ω in s, Y j ω ∂P = ∫ ω in s, W t ω ∂P := by
      let k := flatBatchIdx B (t + 1) j
      have hk1 : 1 ≤ k := flatBatchIdx_pos (Finset.mem_Icc.mp hj).1
      have hkTB : k ≤ T * B := flatBatchIdx_le (Nat.succ_pos t) ht (Finset.mem_Icc.mp hj).2
      have hkN : k ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨hk1, hkTB.trans hMB.2.1⟩
      have hmono : t * B ≤ k - 1 := by
        simpa [Nat.add_sub_cancel] using batch_mul_le_flatBatchIdx_pred B (t + 1)
          (Finset.mem_Icc.mp hj).1
      have hX_eq (ω : Ω) : worObs pop (unflattenIndex B I) (flattenedBatchDist I q B) k ω -
            worRemMean pop (unflattenIndex B I) k ω pop.mStar =
          worStepEst pop (mbExtIndex B T I) (mbExtDist B T I q) k ω - pop.mStar := by
        rw [← worObs_mbExt_eq pop B T I q hk1 hkTB, ← worRemMean_mbExt_eq pop B T I hkTB,
          worObs_sub_worRemMean]
      have hsub := minibatch_substep_step (𝒢.le (k - 1)) ((hadp t).mono (𝒢.mono hmono))
        hW_int (hnn t) (hbet_meas (t + 1) ht1 j hj)
        (X := fun ω ↦ worStepEst pop (mbExtIndex B T I) (mbExtDist B T I q) k ω - pop.mStar)
        (((worStepEst_stronglyMeasurable hExt hkN).mono (𝒢.le k)).sub stronglyMeasurable_const)
        ((integrable_worStepEst hExt hkN).sub (integrable_const pop.mStar))
        (by simpa only [← hX_eq] using hbet_fac (t + 1) ht1 j hj)
        (condExp_mbExt_dev_eq hMB pop ht1 hj (hsupp (t + 1) ht1 j hj))
      have hY_eq : Y j = fun ω ↦ W t ω * (1 + bet (t + 1) j ω *
          (worStepEst pop (mbExtIndex B T I) (mbExtDist B T I q) k ω - pop.mStar)) := by
        ext ω; simp only [Y]; rw [← hX_eq]
      exact ⟨hY_eq ▸ hsub.1, fun s hs ↦ hY_eq ▸ hsub.2 s (𝒢.mono hmono s hs)⟩
    have hW_eq : W (t + 1) = fun ω ↦ (1 / (B : ℝ)) * ∑ j ∈ Finset.Icc 1 B, Y j ω := by
      ext ω; have hBpos : (0 : ℝ) < B := Nat.cast_pos.mpr hMB.1
      have hsum1 : (1 / (B : ℝ)) * ∑ _j ∈ Finset.Icc 1 B, W t ω = W t ω := by
        rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, ← mul_assoc,
          one_div_mul_cancel hBpos.ne', one_mul]
      dsimp only [W] at hsum1 ⊢
      rw [minibatchWealth_succ, ite_eq_left_iff.mpr fun h ↦ absurd ht h, mul_add, mul_one,
        mul_left_comm, Finset.mul_sum]
      conv_lhs => arg 1; rw [← hsum1]
      rw [← mul_add, ← Finset.sum_add_distrib]
      exact congrArg _ (Finset.sum_congr rfl fun j _ ↦ by dsimp only [Y]; ring)
    have hint_sum : Integrable (fun ω ↦ ∑ j ∈ Finset.Icc 1 B, Y j ω) P :=
      integrable_finsetSum _ fun j hj ↦ (hY_prop j hj).1
    refine ⟨(by change Integrable (W (t + 1)) P; rw [hW_eq]; exact hint_sum.const_mul _),
      fun s hs ↦ ?_⟩
    have hBpos : (0 : ℝ) < B := Nat.cast_pos.mpr hMB.1
    change ∫ ω in s, W (t + 1) ω ∂P = ∫ ω in s, W t ω ∂P
    rw [hW_eq, integral_const_mul,
      integral_finsetSum (Finset.Icc 1 B) fun j hj ↦ (hY_prop j hj).1.integrableOn,
      Finset.sum_congr rfl (fun j hj ↦ (hY_prop j hj).2 s hs), Finset.sum_const,
      Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, ← mul_assoc, one_div_mul_cancel hBpos.ne',
      one_mul]
  · have heq : W (t + 1) = W t := funext fun ω ↦ by
      dsimp only [W]; rw [minibatchWealth_succ, ite_eq_right_iff.mpr fun h ↦ absurd h ht]
    exact ⟨(by change Integrable (W (t + 1)) P; rw [heq]; exact hW_int), fun s _ ↦ by
      change ∫ ω in s, W (t + 1) ω ∂P = ∫ ω in s, W t ω ∂P; rw [heq]⟩

/-- **Minibatch test-martingale theorem (integrable batch average)**: assuming only
batch-averaged nonnegativity and termwise integrability, `minibatchWealth` at `m = pop.mStar`
is a test martingale with respect to `minibatchBatchFiltration 𝒢 B`. -/
theorem isTestMartingale_minibatchWealth_of_integrable {N B T : ℕ} [NeZero N] {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {𝒢 : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {pop : AuditPopulation N} {I : ℕ → ℕ → Ω → Fin N} {q : ℕ → Ω → Fin N → ℝ}
    {bet : ℕ → ℕ → Ω → ℝ} (hMB : IsMinibatchWoRSampling B T 𝒢 P I q)
    (hsupp : ∀ t ∈ Finset.Icc 1 T, ∀ j ∈ Finset.Icc 1 B,
      ∀ᵐ ω ∂P, ∀ i ∈ minibatchRemaining I B t j ω,
        pop.weight i * pop.f i ≠ 0 → restrictedDist (minibatchRemaining I B t j ω) (q t ω) i ≠ 0)
    (hbet_meas : ∀ t ∈ Finset.Icc 1 T, ∀ j ∈ Finset.Icc 1 B,
      StronglyMeasurable[𝒢 (flatBatchIdx B t j - 1)] (bet t j))
    (hbatch_fac : ∀ t ∈ Finset.Icc 1 T, 0 ≤ᵐ[P] fun ω ↦ 1 + (1 / (B : ℝ)) *
      ∑ j ∈ Finset.Icc 1 B, bet t j ω *
        (worObs pop (unflattenIndex B I) (flattenedBatchDist I q B) (flatBatchIdx B t j) ω -
          worRemMean pop (unflattenIndex B I) (flatBatchIdx B t j) ω pop.mStar))
    (hint_term : ∀ t ∈ Finset.Icc 1 T, ∀ j ∈ Finset.Icc 1 B,
      Integrable (fun ω ↦ minibatchWealth pop B T I q bet pop.mStar (t - 1) ω *
        (bet t j ω * (worObs pop (unflattenIndex B I) (flattenedBatchDist I q B)
            (flatBatchIdx B t j) ω -
          worRemMean pop (unflattenIndex B I) (flatBatchIdx B t j) ω pop.mStar))) P) :
    IsTestMartingale (minibatchWealth pop B T I q bet pop.mStar)
      (minibatchBatchFiltration 𝒢 B) P := by
  let W := minibatchWealth pop B T I q bet pop.mStar
  let ℱ := minibatchBatchFiltration 𝒢 B
  have hExt := isSequentialWoRSampling_mbExt hMB
  have hadp := stronglyAdapted_minibatchWealth (pop := pop) (m := pop.mStar) hMB hbet_meas
  have hnn : ∀ t, 0 ≤ᵐ[P] W t := ae_nonneg_minibatchWealth_of_batch hbatch_fac
  refine isTestMartingale_of_batch_step hadp rfl hnn fun t hW_int ↦ ?_
  by_cases ht : t < T
  · have ht1 : t + 1 ∈ Finset.Icc 1 T := Finset.mem_Icc.mpr ⟨Nat.succ_pos t, ht⟩
    let Zdev : ℕ → Ω → ℝ := fun j ω ↦ W t ω * (bet (t + 1) j ω *
      (worObs pop (unflattenIndex B I) (flattenedBatchDist I q B)
          (flatBatchIdx B (t + 1) j) ω -
        worRemMean pop (unflattenIndex B I) (flatBatchIdx B (t + 1) j) ω pop.mStar))
    have hZ_int (j : ℕ) (hj : j ∈ Finset.Icc 1 B) : Integrable (Zdev j) P := by
      simpa only [Zdev, Nat.add_sub_cancel] using hint_term (t + 1) ht1 j hj
    have hZ_zero (j : ℕ) (hj : j ∈ Finset.Icc 1 B) (s : Set Ω) (hs : MeasurableSet[ℱ t] s) :
        ∫ ω in s, Zdev j ω ∂P = 0 := by
      let k := flatBatchIdx B (t + 1) j
      have hk1 : 1 ≤ k := flatBatchIdx_pos (Finset.mem_Icc.mp hj).1
      have hkTB : k ≤ T * B := flatBatchIdx_le (Nat.succ_pos t) ht (Finset.mem_Icc.mp hj).2
      have hkN : k ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨hk1, hkTB.trans hMB.2.1⟩
      have hmono : t * B ≤ k - 1 := by
        simpa [Nat.add_sub_cancel] using batch_mul_le_flatBatchIdx_pred B (t + 1)
          (Finset.mem_Icc.mp hj).1
      let g : Ω → ℝ := W t * bet (t + 1) j
      let X : Ω → ℝ := fun ω ↦
        worStepEst pop (mbExtIndex B T I) (mbExtDist B T I q) k ω - pop.mStar
      have hZeq : Zdev j = g * X := by
        ext ω; simp only [Zdev, g, X, Pi.mul_apply]
        change W t ω * (bet (t + 1) j ω * (worObs pop (unflattenIndex B I)
          (flattenedBatchDist I q B) k ω - worRemMean pop (unflattenIndex B I) k ω pop.mStar)) = _
        rw [← worObs_mbExt_eq pop B T I q hk1 hkTB, ← worRemMean_mbExt_eq pop B T I hkTB,
          worObs_sub_worRemMean]; ring
      have hgX_int : Integrable (g * X) P := hZeq ▸ hZ_int j hj
      rw [hZeq, ← setIntegral_condExp (𝒢.le (k - 1)) hgX_int (𝒢.mono hmono s hs)]
      refine setIntegral_eq_zero_of_ae_eq_zero ?_
      have hg_sm : StronglyMeasurable[𝒢 (k - 1)] g :=
        ((hadp t).mono (𝒢.mono hmono)).mul (hbet_meas (t + 1) ht1 j hj)
      filter_upwards [condExp_mul_of_stronglyMeasurable_left hg_sm hgX_int
          ((integrable_worStepEst hExt hkN).sub (integrable_const pop.mStar)),
        condExp_mbExt_dev_eq hMB pop ht1 hj (hsupp (t + 1) ht1 j hj)] with ω hp hc _
      rw [hp, Pi.mul_apply, hc, Pi.zero_apply, mul_zero]
    have hW_eq : W (t + 1) = fun ω ↦ W t ω + (1 / (B : ℝ)) * ∑ j ∈ Finset.Icc 1 B, Zdev j ω := by
      ext ω; dsimp only [W]
      rw [minibatchWealth_succ, ite_eq_left_iff.mpr fun h ↦ absurd ht h, mul_add, mul_one]
      congr 1; rw [mul_left_comm, Finset.mul_sum]
    have hsum_int : Integrable (fun ω ↦ ∑ j ∈ Finset.Icc 1 B, Zdev j ω) P :=
      integrable_finsetSum _ fun j hj ↦ hZ_int j hj
    refine ⟨(by change Integrable (W (t + 1)) P; rw [hW_eq]
                exact hW_int.add (hsum_int.const_mul _)), fun s hs ↦ ?_⟩
    change ∫ ω in s, W (t + 1) ω ∂P = ∫ ω in s, W t ω ∂P
    rw [hW_eq, integral_add hW_int.integrableOn (hsum_int.const_mul _).integrableOn,
      integral_const_mul, integral_finsetSum (Finset.Icc 1 B) fun j hj ↦
        (hZ_int j hj).integrableOn,
      Finset.sum_eq_zero fun j hj ↦ hZ_zero j hj s hs, mul_zero, add_zero]
  · have heq : W (t + 1) = W t := funext fun ω ↦ by
      dsimp only [W]; rw [minibatchWealth_succ, ite_eq_right_iff.mpr fun h ↦ absurd h ht]
    exact ⟨(by change Integrable (W (t + 1)) P; rw [heq]; exact hW_int), fun s _ ↦ by
      change ∫ ω in s, W (t + 1) ω ∂P = ∫ ω in s, W t ω ∂P; rw [heq]⟩

/-- Predictable bounded-increment corollary of
`isTestMartingale_minibatchWealth_of_integrable`. -/
theorem isTestMartingale_minibatchWealth_of_bounded {N B T : ℕ} [NeZero N] {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {𝒢 : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {pop : AuditPopulation N} {I : ℕ → ℕ → Ω → Fin N} {q : ℕ → Ω → Fin N → ℝ}
    {bet : ℕ → ℕ → Ω → ℝ} (hMB : IsMinibatchWoRSampling B T 𝒢 P I q)
    (hsupp : ∀ t ∈ Finset.Icc 1 T, ∀ j ∈ Finset.Icc 1 B,
      ∀ᵐ ω ∂P, ∀ i ∈ minibatchRemaining I B t j ω,
        pop.weight i * pop.f i ≠ 0 → restrictedDist (minibatchRemaining I B t j ω) (q t ω) i ≠ 0)
    (hbet_meas : ∀ t ∈ Finset.Icc 1 T, ∀ j ∈ Finset.Icc 1 B,
      StronglyMeasurable[𝒢 (flatBatchIdx B t j - 1)] (bet t j))
    (hbatch_fac : ∀ t ∈ Finset.Icc 1 T, 0 ≤ᵐ[P] fun ω ↦ 1 + (1 / (B : ℝ)) *
      ∑ j ∈ Finset.Icc 1 B, bet t j ω *
        (worObs pop (unflattenIndex B I) (flattenedBatchDist I q B) (flatBatchIdx B t j) ω -
          worRemMean pop (unflattenIndex B I) (flatBatchIdx B t j) ω pop.mStar))
    (hbound : ∀ t ∈ Finset.Icc 1 T, ∀ j ∈ Finset.Icc 1 B, ∃ C : ℝ, ∀ᵐ ω ∂P,
      |bet t j ω * (worObs pop (unflattenIndex B I) (flattenedBatchDist I q B)
          (flatBatchIdx B t j) ω -
        worRemMean pop (unflattenIndex B I) (flatBatchIdx B t j) ω pop.mStar)| ≤ C) :
    IsTestMartingale (minibatchWealth pop B T I q bet pop.mStar)
      (minibatchBatchFiltration 𝒢 B) P := by
  have hadp := stronglyAdapted_minibatchWealth (pop := pop) (m := pop.mStar) hMB hbet_meas
  let dev : ℕ → ℕ → Ω → ℝ := fun t j ω ↦ bet t j ω *
    (worObs pop (unflattenIndex B I) (flattenedBatchDist I q B) (flatBatchIdx B t j) ω -
      worRemMean pop (unflattenIndex B I) (flatBatchIdx B t j) ω pop.mStar)
  have hW_bdd : ∀ t, ∃ M : ℝ, ∀ᵐ ω ∂P,
      |minibatchWealth pop B T I q bet pop.mStar t ω| ≤ M := fun t ↦ by
    induction t with | zero => exact ⟨1, Eventually.of_forall fun ω ↦ by simp⟩ | succ t ih =>
      obtain ⟨M, hM⟩ := ih
      by_cases ht : t < T
      · have ht1 : t + 1 ∈ Finset.Icc 1 T := Finset.mem_Icc.mpr ⟨Nat.succ_pos t, ht⟩
        have hb' : ∀ j : ℕ, ∃ C : ℝ, j ∈ Finset.Icc 1 B → ∀ᵐ ω ∂P, |dev (t + 1) j ω| ≤ C :=
          fun j ↦ if hj : j ∈ Finset.Icc 1 B then
            let ⟨C, hC⟩ := hbound (t + 1) ht1 j hj; ⟨C, fun _ ↦ hC⟩
          else ⟨0, fun hj' ↦ absurd hj' hj⟩
        choose C hC using hb'
        refine ⟨max M 0 * (1 + (1 / (B : ℝ)) * ∑ j ∈ Finset.Icc 1 B, max (C j) 0), ?_⟩
        have hall : ∀ᵐ ω ∂P, ∀ j ∈ Finset.Icc 1 B, |dev (t + 1) j ω| ≤ max (C j) 0 := by
          filter_upwards [ae_all_iff.mpr fun j : Finset.Icc 1 B ↦ hC j.1 j.2] with ω hω j hj
          exact (hω ⟨j, hj⟩).trans (le_max_left _ _)
        filter_upwards [hM, hall] with ω hMω hω
        rw [minibatchWealth_succ, ite_eq_left_iff.mpr fun h ↦ absurd ht h, abs_mul]
        refine mul_le_mul (hMω.trans (le_max_left _ _)) ((abs_add_le _ _).trans ?_)
          (abs_nonneg _) (le_max_right M 0)
        rw [abs_one, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (B : ℝ))]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
          ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hω)) (by positivity))
      · exact ⟨M, by filter_upwards [hM] with ω hMω; rwa [minibatchWealth_succ,
          ite_eq_right_iff.mpr fun h ↦ absurd h ht]⟩
  refine isTestMartingale_minibatchWealth_of_integrable hMB hsupp hbet_meas hbatch_fac
    fun t ht j hj ↦ ?_
  obtain ⟨M, hM⟩ := hW_bdd (t - 1); obtain ⟨C, hC⟩ := hbound t ht j hj
  have hm_prod : StronglyMeasurable[mΩ]
      (fun ω ↦ minibatchWealth pop B T I q bet pop.mStar (t - 1) ω * dev t j ω) :=
    ((hadp (t - 1)).mono ((minibatchBatchFiltration 𝒢 B).le _)).mul
      (((hbet_meas t ht j hj).mono (𝒢.le _)).mul
        ((flat_obs_sub_rem_stronglyMeasurable hMB (flatBatchIdx_mem_Icc ht hj) pop.mStar).mono
          (𝒢.le _)))
  refine Integrable.of_bound hm_prod.aestronglyMeasurable (max M 0 * max C 0) ?_
  filter_upwards [hM, hC] with ω hMω hCω
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (hMω.trans (le_max_left _ _)) (hCω.trans (le_max_left _ _)) (abs_nonneg _)
    (le_max_right M 0)

/-- Minibatch betting `(1 - δ)`-confidence sequence:
`C_t = {m ∈ [0, 1] | minibatchWealth pop B T I q (bet m) m t ω < 1 / δ}`. -/
def minibatchCS {N : ℕ} {Ω : Type*} (pop : AuditPopulation N) (B T : ℕ)
    (I : ℕ → ℕ → Ω → Fin N) (q : ℕ → Ω → Fin N → ℝ) (bet : ℝ → ℕ → ℕ → Ω → ℝ)
    (δ : ℝ) (t : ℕ) (ω : Ω) : Set ℝ :=
  {m ∈ Set.Icc 0 1 | minibatchWealth pop B T I q (bet m) m t ω < 1 / δ}

lemma minibatchCS_def {N : ℕ} {Ω : Type*} (pop : AuditPopulation N) (B T : ℕ)
    (I : ℕ → ℕ → Ω → Fin N) (q : ℕ → Ω → Fin N → ℝ) (bet : ℝ → ℕ → ℕ → Ω → ℝ)
    (δ : ℝ) (t : ℕ) (ω : Ω) :
    minibatchCS pop B T I q bet δ t ω =
      {m ∈ Set.Icc 0 1 | minibatchWealth pop B T I q (bet m) m t ω < 1 / δ} := rfl

@[simp, grind =]
lemma mem_minibatchCS_iff {N : ℕ} {Ω : Type*} {pop : AuditPopulation N} {B T : ℕ}
    {I : ℕ → ℕ → Ω → Fin N} {q : ℕ → Ω → Fin N → ℝ} {bet : ℝ → ℕ → ℕ → Ω → ℝ}
    {δ : ℝ} {t : ℕ} {ω : Ω} {m : ℝ} :
    m ∈ minibatchCS pop B T I q bet δ t ω ↔
      m ∈ Set.Icc 0 1 ∧ minibatchWealth pop B T I q (bet m) m t ω < 1 / δ := Iff.rfl

theorem minibatchCS_subset_Icc {N : ℕ} {Ω : Type*} (pop : AuditPopulation N) (B T : ℕ)
    (I : ℕ → ℕ → Ω → Fin N) (q : ℕ → Ω → Fin N → ℝ) (bet : ℝ → ℕ → ℕ → Ω → ℝ)
    (δ : ℝ) (t : ℕ) (ω : Ω) :
    minibatchCS pop B T I q bet δ t ω ⊆ Set.Icc 0 1 := fun _ hm ↦ hm.1

private lemma minibatchCS_isAuditConfidenceSeq_of_isTestMartingale {N B T : ℕ} [NeZero N]
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {𝒢 : Filtration ℕ mΩ} {P : Measure Ω}
    [IsProbabilityMeasure P] {pop : AuditPopulation N} {I : ℕ → ℕ → Ω → Fin N}
    {q : ℕ → Ω → Fin N → ℝ} {bet : ℝ → ℕ → ℕ → Ω → ℝ}
    (hTM : IsTestMartingale (minibatchWealth pop B T I q (bet pop.mStar) pop.mStar)
      (minibatchBatchFiltration 𝒢 B) P) {δ : ℝ} (hδ : 0 < δ) :
    IsAuditConfidenceSeq (minibatchBatchFiltration 𝒢 B) P T
      (minibatchCS pop B T I q bet δ) pop.mStar δ := by
  refine ⟨fun t _ ↦ ?_, ?_⟩
  · exact (show {ω | pop.mStar ∈ minibatchCS pop B T I q bet δ t ω} =
        {ω | minibatchWealth pop B T I q (bet pop.mStar) pop.mStar t ω < 1 / δ} from
      Set.ext fun ω ↦ by simp [pop.mStar_mem_Icc]) ▸
        measurableSet_lt (hTM.isEProcess.stronglyAdapted t).measurable measurable_const
  · rw [show {ω | ∃ t ∈ Finset.Icc 1 T, pop.mStar ∉ minibatchCS pop B T I q bet δ t ω} =
        {ω | ∃ t ∈ Finset.Icc 1 T,
          1 / δ ≤ minibatchWealth pop B T I q (bet pop.mStar) pop.mStar t ω} from
      Set.ext fun ω ↦ by simp [pop.mStar_mem_Icc, not_lt]]
    refine (measureReal_mono ?_).trans (hTM.isEProcess.measureReal_exists_one_div_le hδ)
    rintro _ ⟨t, _, ht⟩; exact ⟨t, ht⟩

/-- **Minibatch confidence sequence validity**: under
`IsMinibatchWoRSampling` and nonnegative individual factors, `minibatchCS` is an
`IsAuditConfidenceSeq` for `pop.mStar` over `1 ≤ t ≤ T` at level `δ`. -/
theorem minibatchCS_isAuditConfidenceSeq {N B T : ℕ} [NeZero N] {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {𝒢 : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {pop : AuditPopulation N} {I : ℕ → ℕ → Ω → Fin N} {q : ℕ → Ω → Fin N → ℝ}
    {bet : ℝ → ℕ → ℕ → Ω → ℝ} (hMB : IsMinibatchWoRSampling B T 𝒢 P I q)
    (hsupp : ∀ t ∈ Finset.Icc 1 T, ∀ j ∈ Finset.Icc 1 B,
      ∀ᵐ ω ∂P, ∀ i ∈ minibatchRemaining I B t j ω,
        pop.weight i * pop.f i ≠ 0 → restrictedDist (minibatchRemaining I B t j ω) (q t ω) i ≠ 0)
    (hbet_meas : ∀ t ∈ Finset.Icc 1 T, ∀ j ∈ Finset.Icc 1 B,
      StronglyMeasurable[𝒢 (flatBatchIdx B t j - 1)] (bet pop.mStar t j))
    (hbet_fac : ∀ t ∈ Finset.Icc 1 T, ∀ j ∈ Finset.Icc 1 B, 0 ≤ᵐ[P] fun ω ↦
      1 + bet pop.mStar t j ω * (worObs pop (unflattenIndex B I) (flattenedBatchDist I q B)
          (flatBatchIdx B t j) ω -
        worRemMean pop (unflattenIndex B I) (flatBatchIdx B t j) ω pop.mStar))
    {δ : ℝ} (hδ : 0 < δ) :
    IsAuditConfidenceSeq (minibatchBatchFiltration 𝒢 B) P T
      (minibatchCS pop B T I q bet δ) pop.mStar δ :=
  minibatchCS_isAuditConfidenceSeq_of_isTestMartingale
    (isTestMartingale_minibatchWealth hMB hsupp hbet_meas hbet_fac) hδ

/-- **Minibatch confidence sequence validity (integrable batch average)**. -/
theorem minibatchCS_isAuditConfidenceSeq_of_integrable {N B T : ℕ} [NeZero N] {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {𝒢 : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {pop : AuditPopulation N} {I : ℕ → ℕ → Ω → Fin N} {q : ℕ → Ω → Fin N → ℝ}
    {bet : ℝ → ℕ → ℕ → Ω → ℝ} (hMB : IsMinibatchWoRSampling B T 𝒢 P I q)
    (hsupp : ∀ t ∈ Finset.Icc 1 T, ∀ j ∈ Finset.Icc 1 B,
      ∀ᵐ ω ∂P, ∀ i ∈ minibatchRemaining I B t j ω,
        pop.weight i * pop.f i ≠ 0 → restrictedDist (minibatchRemaining I B t j ω) (q t ω) i ≠ 0)
    (hbet_meas : ∀ t ∈ Finset.Icc 1 T, ∀ j ∈ Finset.Icc 1 B,
      StronglyMeasurable[𝒢 (flatBatchIdx B t j - 1)] (bet pop.mStar t j))
    (hbatch_fac : ∀ t ∈ Finset.Icc 1 T, 0 ≤ᵐ[P] fun ω ↦ 1 + (1 / (B : ℝ)) *
      ∑ j ∈ Finset.Icc 1 B, bet pop.mStar t j ω *
        (worObs pop (unflattenIndex B I) (flattenedBatchDist I q B) (flatBatchIdx B t j) ω -
          worRemMean pop (unflattenIndex B I) (flatBatchIdx B t j) ω pop.mStar))
    (hint_term : ∀ t ∈ Finset.Icc 1 T, ∀ j ∈ Finset.Icc 1 B,
      Integrable (fun ω ↦ minibatchWealth pop B T I q (bet pop.mStar) pop.mStar (t - 1) ω *
        (bet pop.mStar t j ω * (worObs pop (unflattenIndex B I) (flattenedBatchDist I q B)
            (flatBatchIdx B t j) ω -
          worRemMean pop (unflattenIndex B I) (flatBatchIdx B t j) ω pop.mStar))) P)
    {δ : ℝ} (hδ : 0 < δ) :
    IsAuditConfidenceSeq (minibatchBatchFiltration 𝒢 B) P T
      (minibatchCS pop B T I q bet δ) pop.mStar δ :=
  minibatchCS_isAuditConfidenceSeq_of_isTestMartingale
    (isTestMartingale_minibatchWealth_of_integrable hMB hsupp hbet_meas hbatch_fac hint_term) hδ

/-! ### 3. Alternative definitions of RLFA: testing-based RLFA (Appendix C) -/

/-- Testing-based RLFA stopping time (`\label{sec:alt-defs}`, lines 85–86):
`τ(ε, δ) = min {t ∈ [1, N] : C_t ⊆ (ε, 1]} ∪ {N}`. -/
def testingStopTime {Ω : Type*} (N : ℕ) (ε : ℝ) (C : ℕ → Ω → Set ℝ) (ω : Ω) : ℕ := by
  classical
  exact if h : ∃ t ∈ Finset.Icc 1 N, C t ω ⊆ Set.Ioc ε 1 then Nat.find h else N

theorem testingStopTime_mem_Icc {Ω : Type*} {N : ℕ} (hN : 1 ≤ N) (ε : ℝ) (C : ℕ → Ω → Set ℝ)
    (ω : Ω) : testingStopTime N ε C ω ∈ Finset.Icc 1 N := by
  classical
  dsimp only [testingStopTime]; split_ifs with h
  · exact (Nat.find_spec h).1
  · exact Finset.mem_Icc.mpr ⟨hN, le_rfl⟩

theorem isFiniteHorizonStoppingTime_testingStopTime {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {N : ℕ} (hN : 1 ≤ N) (ε : ℝ) (C : ℕ → Ω → Set ℝ)
    (hC : ∀ t ∈ Finset.Icc 1 N, MeasurableSet[ℱ t] {ω | C t ω ⊆ Set.Ioc ε 1}) :
    IsFiniteHorizonStoppingTime ℱ N (testingStopTime N ε C) := by
  classical
  refine ⟨fun t ↦ ?_, testingStopTime_mem_Icc hN ε C⟩
  by_cases ht : N ≤ t
  · rw [show {ω | testingStopTime N ε C ω ≤ t} = Set.univ from Set.eq_univ_iff_forall.mpr
      fun ω ↦ (Finset.mem_Icc.mp (testingStopTime_mem_Icc hN ε C ω)).2.trans ht]
    exact MeasurableSet.univ
  · push Not at ht
    have hset : {ω | testingStopTime N ε C ω ≤ t} =
        ⋃ s ∈ Finset.Icc 1 t, {ω | C s ω ⊆ Set.Ioc ε 1} := by
      ext ω; simp only [mem_ofPred_eq, mem_iUnion, exists_prop, testingStopTime]
      split_ifs with h
      · rw [Nat.find_le_iff]
        exact ⟨fun ⟨s, hst, hsN, hCs⟩ ↦
            ⟨s, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hsN).1, hst⟩, hCs⟩,
          fun ⟨s, hs, hCs⟩ ↦ let ⟨hs1, hst⟩ := Finset.mem_Icc.mp hs
            ⟨s, hst, Finset.mem_Icc.mpr ⟨hs1, hst.trans ht.le⟩, hCs⟩⟩
      · exact ⟨fun hle ↦ (ht.not_ge hle).elim, fun ⟨s, hs, hCs⟩ ↦ (h ⟨s, Finset.mem_Icc.mpr
          ⟨(Finset.mem_Icc.mp hs).1, (Finset.mem_Icc.mp hs).2.trans ht.le⟩, hCs⟩).elim⟩
    rw [hset]
    refine Finset.measurableSet_biUnion _ fun s hs ↦ ℱ.mono (Finset.mem_Icc.mp hs).2 _
      (hC s (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hs).1,
        (Finset.mem_Icc.mp hs).2.trans ht.le⟩))

/-- Rejection predicate for testing-based RLFA: `C (testingStopTime N ε C ω) ω ⊆ Set.Ioc ε 1`. -/
def testingRejects {Ω : Type*} (N : ℕ) (ε : ℝ) (C : ℕ → Ω → Set ℝ) (ω : Ω) : Prop :=
  C (testingStopTime N ε C ω) ω ⊆ Set.Ioc ε 1

lemma testingRejects_def {Ω : Type*} (N : ℕ) (ε : ℝ) (C : ℕ → Ω → Set ℝ) (ω : Ω) :
    testingRejects N ε C ω = (C (testingStopTime N ε C ω) ω ⊆ Set.Ioc ε 1) := rfl

lemma testingRejects_iff {Ω : Type*} (N : ℕ) (ε : ℝ) (C : ℕ → Ω → Set ℝ) (ω : Ω) :
    testingRejects N ε C ω ↔ C (testingStopTime N ε C ω) ω ⊆ Set.Ioc ε 1 := Iff.rfl

theorem testingRejects_iff_exists {Ω : Type*} {N : ℕ} (hN : 1 ≤ N) (ε : ℝ) (C : ℕ → Ω → Set ℝ)
    (ω : Ω) : testingRejects N ε C ω ↔ ∃ t ∈ Finset.Icc 1 N, C t ω ⊆ Set.Ioc ε 1 := by
  classical
  refine ⟨fun hrej ↦ ⟨testingStopTime N ε C ω, testingStopTime_mem_Icc hN ε C ω, hrej⟩,
    fun h ↦ ?_⟩
  rw [testingRejects_def, testingStopTime]; split_ifs; exact (Nat.find_spec h).2

theorem testingRejects_of_mem_lt_width {Ω : Type*} {N : ℕ} (ε m_star : ℝ)
    (C : ℕ → Ω → Set ℝ) {t : ℕ} (ht : t ∈ Finset.Icc 1 N) {ω : Ω}
    (hm : m_star ∈ C t ω) (hw : setWidth (C t ω) < m_star - ε) (hsub : C t ω ⊆ Set.Icc 0 1) :
    testingRejects N ε C ω := by
  have hN : 1 ≤ N := (Finset.mem_Icc.mp ht).1.trans (Finset.mem_Icc.mp ht).2
  refine (testingRejects_iff_exists hN ε C ω).mpr ⟨t, ht, fun x hx ↦ ⟨?_, (hsub hx).2⟩⟩
  have hdist : dist m_star x ≤ setWidth (C t ω) :=
    Metric.dist_le_diam_of_mem ((Metric.isBounded_Icc 0 1).subset hsub) hm hx
  rw [Real.dist_eq] at hdist; linarith [le_abs_self (m_star - x)]

private lemma prob_all_mem_CS {N : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P] {C : ℕ → Ω → Set ℝ}
    {m δ : ℝ} (hCS : IsAuditConfidenceSeq ℱ P N C m δ) {S : Set Ω}
    (hS : ∀ ω, (∀ t ∈ Finset.Icc 1 N, m ∈ C t ω) → ω ∈ S) : 1 - δ ≤ P.real S := by
  let A : Set Ω := {ω | ∃ t ∈ Finset.Icc 1 N, m ∉ C t ω}
  have hAm : MeasurableSet A :=
    (show A = ⋃ t ∈ Finset.Icc 1 N, {ω | m ∈ C t ω}ᶜ from Set.ext fun ω ↦ by simp [A]) ▸
      Finset.measurableSet_biUnion _ fun t ht ↦ (ℱ.le t _ (hCS.measurableSet_mem ht)).compl
  have hsub : Aᶜ ⊆ S := fun ω hω ↦ hS ω (by
    simpa only [A, Set.mem_compl_iff, mem_ofPred_eq, not_exists, not_and, not_not] using hω)
  refine le_trans ?_ (measureReal_mono hsub)
  rw [measureReal_compl hAm, probReal_univ]; linarith [hCS.measureReal_exists_notMem_le]

/-- **Power of testing-based RLFA under `m* > ε`**: if `C` is a `(1 - δ)`-CS for `pop.mStar` and
reaches width `< pop.mStar - ε` inside `[0, 1]` by horizon `N`, `testingRejects` holds with
probability at least `1 - δ`. -/
theorem testingRejects_power_of_lt_width {N : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    (pop : AuditPopulation N) (C : ℕ → Ω → Set ℝ) {ε δ : ℝ}
    (hCS : IsAuditConfidenceSeq ℱ P N C pop.mStar δ)
    (hterm : ∀ ω, ∃ t ∈ Finset.Icc 1 N, setWidth (C t ω) < pop.mStar - ε ∧ C t ω ⊆ Set.Icc 0 1) :
    1 - δ ≤ P.real {ω | testingRejects N ε C ω} :=
  prob_all_mem_CS hCS fun ω hall ↦
    let ⟨t, ht, hw, hc⟩ := hterm ω
    testingRejects_of_mem_lt_width ε pop.mStar C ht (hall t ht) hw hc

theorem testingRejects_power_of_zero_width {N : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P] (hN : 1 ≤ N)
    (pop : AuditPopulation N) (C : ℕ → Ω → Set ℝ) {ε δ : ℝ}
    (hCS : IsAuditConfidenceSeq ℱ P N C pop.mStar δ) (hε : ε < pop.mStar)
    (hzero : ∀ ω, setWidth (C N ω) = 0 ∧ C N ω ⊆ Set.Icc 0 1) :
    1 - δ ≤ P.real {ω | testingRejects N ε C ω} :=
  testingRejects_power_of_lt_width pop C hCS fun ω ↦
    ⟨N, Finset.mem_Icc.mpr ⟨hN, le_rfl⟩, (hzero ω).1 ▸ sub_pos.mpr hε, (hzero ω).2⟩

/-- Adaptive `N = 2` WoR rule drawing `0` with probability `2 / 3` and `1` with probability
`1 / 3` at step `1`. -/
def counterexampleTestingRule (k : ℕ) (p : Fin k → Fin 2) : Fin 2 → ℝ :=
  match k with
  | 0 => ![2 / 3, 1 / 3]
  | _ + 1 => uniformRemainingDist (Finset.univ \ Finset.univ.image p)

theorem isAdaptiveWoRRule_counterexampleTestingRule :
    IsAdaptiveWoRRule 2 counterexampleTestingRule := by
  intro k hk p _; rcases k with _ | k
  · rw [show (Finset.univ : Finset (Fin 2)) \ Finset.univ.image p = Finset.univ by ext; simp]
    refine ⟨fun i ↦ by fin_cases i <;> norm_num [counterexampleTestingRule],
      fun i hi ↦ absurd (Finset.mem_univ i) hi,
      by simp [counterexampleTestingRule, Fin.sum_univ_two]; norm_num⟩
  · obtain ⟨x, hx⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (Finset.card_image_le.trans_lt (by simpa using hk) :
        (Finset.univ.image p).card < (Finset.univ : Finset (Fin 2)).card)
    exact isRemainingDist_uniformRemainingDist ⟨x, Finset.mem_sdiff.mpr hx⟩

/-- **Counterexample to probability-1 confirmation under `m* ≤ ε`**: on `WoRSpace 2` with
`M = ![1, 1]`, `f = ![0, 1]` (`m* = 1/2`), `ε = 1/2`, `δ = 1/3`, and `q_1 = ![2/3, 1/3]`,
`combinedCS` is a valid `(1 - δ)`-confidence sequence with `setWidth (C 2 ω) = 0` everywhere,
yet `testingRejects 2 ε C` occurs with probability `1 / 3 > 0`. -/
theorem counterexample_testingRLFA_prob_one :
    let pop := counterexampleSupportMaxPop
    let hrule := isAdaptiveWoRRule_counterexampleTestingRule
    let P := worSpaceMeasure counterexampleTestingRule hrule
    let I := worSpaceIndex 2
    let q := worSpaceStrategy 2 counterexampleTestingRule
    let bet : ℝ → ℕ → WoRSpace 2 → ℝ := fun m t _ ↦ if t = 1 ∧ m ≤ 1 / 2 then 2 else 0
    let ε : ℝ := 1 / 2
    let δ : ℝ := 1 / 3
    let C := combinedCS pop I q bet δ
    pop.mStar = 1 / 2 ∧ pop.mStar ≤ ε ∧
      IsAuditConfidenceSeq (worSpaceFiltration 2) P 2 C pop.mStar δ ∧
      (∀ ω : WoRSpace 2, setWidth (C 2 ω) = 0 ∧ C 2 ω ⊆ Set.Icc 0 1) ∧
      P.real {ω | testingRejects 2 ε C ω} = 1 / 3 ∧
      P.real {ω | ¬ testingRejects 2 ε C ω} = 2 / 3 := by
  dsimp only
  let pop := counterexampleSupportMaxPop; let hrule := isAdaptiveWoRRule_counterexampleTestingRule
  let P := worSpaceMeasure counterexampleTestingRule hrule; let I := worSpaceIndex 2
  let q := worSpaceStrategy 2 counterexampleTestingRule
  let bet : ℝ → ℕ → WoRSpace 2 → ℝ := fun m t _ ↦ if t = 1 ∧ m ≤ 1 / 2 then 2 else 0
  let ε : ℝ := 1 / 2; let δ : ℝ := 1 / 3; let C := combinedCS pop I q bet δ
  have hmstar : pop.mStar = 1 / 2 := counterexample_bet_le_inv_support_max.1
  have hM : pop.M = ![1, 1] := rfl
  have hf : pop.f = ![0, 1] := rfl
  have hw_eval (i : Fin 2) : pop.weight i = ![1 / 2, 1 / 2] i := by
    fin_cases i <;> simp [pop, AuditPopulation.weight_def, txWeight_def, totalMonetaryValue_def,
      hM, Fin.sum_univ_two] <;> norm_num
  have hWoR := isSequentialWoRSampling_worSpaceMeasure counterexampleTestingRule hrule
  have hq1 (ω : WoRSpace 2) : q 1 ω = ![2 / 3, 1 / 3] := rfl
  have hsupp : ∀ t ∈ Finset.Icc 1 2, ∀ᵐ ω ∂P, ∀ i ∈ remainingIndices I t ω,
      pop.weight i * pop.f i ≠ 0 → q t ω i ≠ 0 :=
    fun t ht ↦ Eventually.of_forall fun ω i hi _ ↦ by
      rcases Finset.mem_Icc.mp ht with ⟨ht1, ht2⟩; interval_cases t
      · rw [hq1 ω]; fin_cases i <;> norm_num
      · have himg : remainingIndices I 2 ω =
            Finset.univ \ Finset.univ.image (worSpacePrefix 2 1 ω) := by
          rw [remainingIndices_def]; refine congrArg (Finset.univ \ ·) ?_
          ext x; simp only [Finset.mem_image, Finset.mem_Ico, Finset.mem_univ, true_and,
            worSpacePrefix_def]
          exact ⟨fun ⟨r, hr, h⟩ ↦ ⟨⟨r - 1, by omega⟩, by simpa [show r - 1 + 1 = r by omega]⟩,
            fun ⟨r, h⟩ ↦ ⟨r.1 + 1, ⟨Nat.succ_pos _, by omega⟩, h⟩⟩
        change uniformRemainingDist
          (Finset.univ \ Finset.univ.image (worSpacePrefix 2 1 ω)) i ≠ 0
        rw [uniformRemainingDist_of_mem (himg ▸ hi)]
        exact one_div_ne_zero (Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨i, himg ▸ hi⟩)).ne'
  have hbet_fac : ∀ t ∈ Finset.Icc 1 2, 0 ≤ᵐ[P] fun ω ↦ 1 + bet pop.mStar t ω *
      (worObs pop I q t ω - worRemMean pop I t ω pop.mStar) := fun t ht ↦
    Eventually.of_forall fun ω ↦ by
      dsimp only; rcases Finset.mem_Icc.mp ht with ⟨ht1, ht2⟩; interval_cases t
      · rw [show bet pop.mStar 1 ω = 2 by simp [bet, hmstar],
          show worRemMean pop I 1 ω pop.mStar = 1 / 2 by simp [worRemMean_def, hmstar]]
        exact one_add_bet_mul_nonneg_of_le_inv_rem (worObs_nonneg pop I q 1 (fun ω' i ↦ by
          rw [hq1 ω']; fin_cases i <;> norm_num) ω) zero_le_two (Or.inr (by norm_num))
      · simp [show bet pop.mStar 2 ω = 0 by simp [bet]]
  have hCS := combinedCS_isAuditConfidenceSeq hWoR hsupp (fun _ _ ↦ stronglyMeasurable_const)
    hbet_fac (show (0 : ℝ) < δ by norm_num [δ])
  have hzero : ∀ ω : WoRSpace 2, setWidth (C 2 ω) = 0 ∧ C 2 ω ⊆ Set.Icc 0 1 := fun ω ↦
    ⟨le_antisymm ((setWidth_combinedCS_le_logicalCS pop I q bet δ (by decide) ω).trans_eq (by
      rw [setWidth_logicalCS, remainingIndices_worSpaceIndex_succ_N_eq_empty ω,
        Finset.sum_empty])) (setWidth_nonneg _),
      (combinedCS_subset_bettingCS pop I q bet δ (by decide) ω).trans
        (bettingCS_subset_Icc pop I q bet δ 2 ω)⟩
  let ω₀ : WoRSpace 2 := ⟨![0, 1], fun a b h ↦ by fin_cases a <;> fin_cases b <;> simp_all⟩
  let ω₁ : WoRSpace 2 := ⟨![1, 0], fun a b h ↦ by fin_cases a <;> fin_cases b <;> simp_all⟩
  have hrej₁ : testingRejects 2 ε C ω₁ := by
    refine (testingRejects_iff_exists (by decide) ε C ω₁).mpr ⟨1, by decide, fun m hm ↦ ?_⟩
    have hm_b := ((mem_combinedCS_iff.mp hm).2 1 (by decide)).1
    refine ⟨?_, (mem_bettingCS_iff.mp hm_b).1.2⟩; by_contra hle; push Not at hle
    dsimp only [ε] at hle
    have hobs1 : worObs pop I q 1 ω₁ = 3 / 2 := by
      rw [worObs_def, stepObs_def, show I 1 ω₁ = 1 from rfl, hq1 ω₁, hw_eval, hf]
      norm_num
    have hw1 : worWealth pop I q (bet m) m 1 ω₁ = 4 - 2 * m := by
      rw [worWealth_succ_of_le _ _ _ _ _ (by decide), worWealth_zero, one_mul, hobs1,
        worRemMean_def, Finset.Ico_self, Finset.sum_empty, sub_zero,
        show bet m 1 ω₁ = 2 from ite_eq_left_iff.mpr fun h ↦ absurd ⟨rfl, by linarith⟩ h]
      ring
    have hm_lt := (mem_bettingCS_iff.mp hm_b).2
    rw [hw1] at hm_lt; norm_num [δ] at hm_lt; linarith
  have hnot_rej₀ : ¬ testingRejects 2 ε C ω₀ := by
    rw [testingRejects_iff_exists (by decide) ε C ω₀]; rintro ⟨t, ht, hsub⟩
    have hm_in : (1 / 2 : ℝ) ∈ C t ω₀ := by
      refine mem_combinedCS_iff.mpr ⟨⟨by norm_num, by norm_num⟩, fun s hs ↦ ?_⟩
      have hobs1 : worObs pop I q 1 ω₀ = 0 := by
        rw [worObs_def, stepObs_def, show I 1 ω₀ = 0 from rfl, hf]; simp
      have hw1 : worWealth pop I q (bet (1 / 2)) (1 / 2) 1 ω₀ = 0 := by
        rw [worWealth_succ_of_le _ _ _ _ _ (by decide), worWealth_zero, one_mul, hobs1,
          worRemMean_def, Finset.Ico_self, Finset.sum_empty, sub_zero,
          show bet (1 / 2) 1 ω₀ = 2 by simp [bet]]; norm_num
      have hs12 : s = 1 ∨ s = 2 := by
        have := Finset.mem_Icc.mp hs; have := (Finset.mem_Icc.mp ht).2; omega
      rcases hs12 with rfl | rfl
      · refine ⟨mem_bettingCS_iff.mpr ⟨⟨by norm_num, by norm_num⟩, by rw [hw1]; norm_num [δ]⟩,
          mem_logicalCS_iff.mpr ⟨?_, ?_⟩⟩
        · simp [logicalLower_def, show I 1 ω₀ = 0 from rfl, pop, hf]
        · have hrem : remainingIndices I (1 + 1) ω₀ = {1} := by
            ext x; fin_cases x <;> simp [remainingIndices_def, ω₀, I]
          rw [logicalUpper_def, logicalLower_def, Finset.Icc_self, Finset.sum_singleton,
            show I 1 ω₀ = 0 from rfl, hrem, Finset.sum_singleton, hw_eval, hw_eval, hf]
          norm_num
      · refine ⟨mem_bettingCS_iff.mpr ⟨⟨by norm_num, by norm_num⟩, by
            rw [worWealth_succ_of_le _ _ _ _ _ le_rfl, hw1, zero_mul]; norm_num [δ]⟩, ?_⟩
        rw [← hmstar]
        refine mStar_mem_logicalCS_of_pairwise_ne pop I fun j₁ hj₁ j₂ hj₂ hne ↦ ?_
        rcases Finset.mem_Icc.mp hj₁ with ⟨_, _⟩; rcases Finset.mem_Icc.mp hj₂ with ⟨_, _⟩
        interval_cases j₁ <;> interval_cases j₂ <;> simp_all [ω₀, I]
    have hmem_ioc := hsub hm_in; norm_num [ε] at hmem_ioc
  have hcases (ω : WoRSpace 2) : ω = ω₀ ∨ ω = ω₁ := by
    have hne : (ω.1 1).1 ≠ (ω.1 0).1 := fun h ↦ absurd (ω.2 (Fin.ext h)) (by decide)
    rcases (by have := (ω.1 0).2; omega : (ω.1 0).1 = 0 ∨ (ω.1 0).1 = 1) with h0 | h0
    · left; ext i; have h1 : (ω.1 1).1 = 1 := by have := (ω.1 1).2; omega
      fin_cases i <;> simp [ω₀, h0, h1]
    · right; ext i; have h1 : (ω.1 1).1 = 0 := by have := (ω.1 1).2; omega
      fin_cases i <;> simp [ω₁, h0, h1]
  have hne₀₁ : ω₀ ≠ ω₁ := fun h ↦ by simpa [ω₀, ω₁] using congrFun (congrArg Subtype.val h) 0
  have hset_rej : {ω | testingRejects 2 ε C ω} = {ω₁} := by
    ext ω; rcases hcases ω with rfl | rfl <;> simp [hrej₁, hnot_rej₀, hne₀₁]
  have hw₁ : worSpaceWeight counterexampleTestingRule ω₁ = 1 / 3 := by
    have hp0 : worSpacePrefix 2 0 ω₁ = Fin.elim0 := by ext j; exact j.elim0
    have hp1 : worSpacePrefix 2 1 ω₁ = ![1] := by ext j; fin_cases j; rfl
    change (∏ k : Fin 2, counterexampleTestingRule k.1 (worSpacePrefix 2 k.1 ω₁) (ω₁.1 k)) =
      1 / 3
    rw [Fin.prod_univ_two]
    change (counterexampleTestingRule 0 (worSpacePrefix 2 0 ω₁) (ω₁.1 0)) *
      (counterexampleTestingRule 1 (worSpacePrefix 2 1 ω₁) (ω₁.1 1)) = 1 / 3
    rw [hp0, hp1]
    change (1 / 3 : ℝ) * uniformRemainingDist ((Finset.univ : Finset (Fin 2)) \
      Finset.univ.image (![1] : Fin 1 → Fin 2)) 0 = 1 / 3
    rw [uniformRemainingDist_of_mem (by decide),
      show ((Finset.univ : Finset (Fin 2)) \ Finset.univ.image (![1] : Fin 1 → Fin 2)).card = 1 by
        decide]
    norm_num
  have hprob_rej : P.real {ω | testingRejects 2 ε C ω} = 1 / 3 := by
    have hmass : P {ω₁} = ENNReal.ofReal (worSpaceWeight counterexampleTestingRule ω₁) :=
      (PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _)).trans
        (PMF.ofFintype_apply _ ω₁)
    rw [hset_rej, measureReal_def, hmass, hw₁, ENNReal.toReal_ofReal (by norm_num)]
  have hprob_conf : P.real {ω | ¬ testingRejects 2 ε C ω} = 2 / 3 := by
    have : IsProbabilityMeasure P :=
      show IsProbabilityMeasure (worSpaceMeasure _ _) from inferInstance
    rw [show {ω | ¬ testingRejects 2 ε C ω} = {ω | testingRejects 2 ε C ω}ᶜ from rfl,
      measureReal_compl (hset_rej ▸ MeasurableSet.singleton ω₁), probReal_univ, hprob_rej]
    norm_num
  exact ⟨hmstar, by linarith, hCS, hzero, hprob_rej, hprob_conf⟩

/-- **Repaired confirmation bound under `m* ≤ ε`**: for any `(1 - δ)`-CS `C` with `1 ≤ N`, if
`pop.mStar ≤ ε`, then `¬ testingRejects N ε C` holds with probability `≥ 1 - δ`. -/
theorem testingConfirm_prob_ge_one_sub_delta {N : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P] (hN : 1 ≤ N)
    (pop : AuditPopulation N) (C : ℕ → Ω → Set ℝ) {ε δ : ℝ}
    (hCS : IsAuditConfidenceSeq ℱ P N C pop.mStar δ) (hm : pop.mStar ≤ ε) :
    1 - δ ≤ P.real {ω | ¬ testingRejects N ε C ω} :=
  prob_all_mem_CS hCS fun ω hall hrej ↦
    by linarith [(hrej (hall _ (testingStopTime_mem_Icc hN ε C ω))).1]

/-- **Probability-1 confirmation under zero miscoverage (`δ = 0`)**. -/
theorem testingConfirm_prob_one_of_zero_miscoverage {N : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P] (hN : 1 ≤ N)
    (pop : AuditPopulation N) (C : ℕ → Ω → Set ℝ) {ε : ℝ}
    (hCS : IsAuditConfidenceSeq ℱ P N C pop.mStar 0) (hm : pop.mStar ≤ ε) :
    P.real {ω | ¬ testingRejects N ε C ω} = 1 :=
  le_antisymm ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)
    (by simpa only [sub_zero] using testingConfirm_prob_ge_one_sub_delta hN pop C hCS hm)

/-! ### 4. Shifted CS for the remaining misstated fraction (Appendix C) -/

/-- Known cumulative audited misstated fraction `∑ j ∈ [1, t], π(I_j) f(I_j)` after `t`
queries. -/
def auditedFrac {N : ℕ} {Ω : Type*} (pop : AuditPopulation N) (I : ℕ → Ω → Fin N)
    (t : ℕ) (ω : Ω) : ℝ := ∑ j ∈ Finset.Icc 1 t, pop.weight (I j ω) * pop.f (I j ω)

@[grind =]
lemma auditedFrac_def {N : ℕ} {Ω : Type*} (pop : AuditPopulation N) (I : ℕ → Ω → Fin N)
    (t : ℕ) (ω : Ω) :
    auditedFrac pop I t ω = ∑ j ∈ Finset.Icc 1 t, pop.weight (I j ω) * pop.f (I j ω) := rfl

@[simp, grind =]
lemma auditedFrac_zero {N : ℕ} {Ω : Type*} (pop : AuditPopulation N) (I : ℕ → Ω → Fin N)
    (ω : Ω) : auditedFrac pop I 0 ω = 0 := by simp [auditedFrac_def]

lemma auditedFrac_eq_logicalLower {N : ℕ} {Ω : Type*} (pop : AuditPopulation N)
    (I : ℕ → Ω → Fin N) (t : ℕ) (ω : Ω) : auditedFrac pop I t ω = logicalLower pop I t ω := rfl

lemma worRemMean_succ_eq_sub_auditedFrac {N : ℕ} {Ω : Type*} (pop : AuditPopulation N)
    (I : ℕ → Ω → Fin N) (t : ℕ) (ω : Ω) (m : ℝ) :
    worRemMean pop I (t + 1) ω m = m - auditedFrac pop I t ω := by
  rw [worRemMean_def, auditedFrac_def]; congr 1

/-- Shifted confidence sequence for the remaining misstated fraction after `t` queries
(`\label{sec:alt-defs}`, lines 88–89): `C_rem(t) = {x | x + auditedFrac pop I t ω ∈ C t ω}`. -/
def shiftedRemainingCS {N : ℕ} {Ω : Type*} (pop : AuditPopulation N) (I : ℕ → Ω → Fin N)
    (C : ℕ → Ω → Set ℝ) (t : ℕ) (ω : Ω) : Set ℝ :=
  {x | x + auditedFrac pop I t ω ∈ C t ω}

lemma shiftedRemainingCS_def {N : ℕ} {Ω : Type*} (pop : AuditPopulation N) (I : ℕ → Ω → Fin N)
    (C : ℕ → Ω → Set ℝ) (t : ℕ) (ω : Ω) :
    shiftedRemainingCS pop I C t ω = {x | x + auditedFrac pop I t ω ∈ C t ω} := rfl

@[simp, grind =]
lemma mem_shiftedRemainingCS_iff {N : ℕ} {Ω : Type*} {pop : AuditPopulation N}
    {I : ℕ → Ω → Fin N} {C : ℕ → Ω → Set ℝ} {t : ℕ} {ω : Ω} {x : ℝ} :
    x ∈ shiftedRemainingCS pop I C t ω ↔ x + auditedFrac pop I t ω ∈ C t ω := Iff.rfl

theorem shiftedRemainingCS_Icc {N : ℕ} {Ω : Type*} (pop : AuditPopulation N)
    (I : ℕ → Ω → Fin N) (a b : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) :
    shiftedRemainingCS pop I (fun s ω' ↦ Set.Icc (a s ω') (b s ω')) t ω =
      Set.Icc (a t ω - auditedFrac pop I t ω) (b t ω - auditedFrac pop I t ω) := by
  ext x; simp only [mem_shiftedRemainingCS_iff, Set.mem_Icc, sub_le_iff_le_add, le_sub_iff_add_le]

@[grind =]
theorem worRemMean_succ_mem_shiftedRemainingCS_iff {N : ℕ} {Ω : Type*} (pop : AuditPopulation N)
    (I : ℕ → Ω → Fin N) (C : ℕ → Ω → Set ℝ) (t : ℕ) (ω : Ω) (m : ℝ) :
    worRemMean pop I (t + 1) ω m ∈ shiftedRemainingCS pop I C t ω ↔ m ∈ C t ω := by
  rw [mem_shiftedRemainingCS_iff, worRemMean_succ_eq_sub_auditedFrac, sub_add_cancel]

theorem shiftedRemainingCS_measurableSet {N : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} (pop : AuditPopulation N) (I : ℕ → Ω → Fin N) (C : ℕ → Ω → Set ℝ)
    {m : ℝ} (hC : ∀ t ∈ Finset.Icc 1 N, MeasurableSet[ℱ t] {ω | m ∈ C t ω}) :
    ∀ t ∈ Finset.Icc 1 N, MeasurableSet[ℱ t]
        {ω | worRemMean pop I (t + 1) ω m ∈ shiftedRemainingCS pop I C t ω} :=
  fun t ht ↦ (show {ω | worRemMean pop I (t + 1) ω m ∈ shiftedRemainingCS pop I C t ω} =
      {ω | m ∈ C t ω} from Set.ext fun ω ↦
        worRemMean_succ_mem_shiftedRemainingCS_iff pop I C t ω m) ▸ hC t ht

theorem shiftedRemainingCS_miscoverage_prob_eq {N : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) (pop : AuditPopulation N) (I : ℕ → Ω → Fin N) (C : ℕ → Ω → Set ℝ) :
    P.real {ω | ∃ t ∈ Finset.Icc 1 N,
        worRemMean pop I (t + 1) ω pop.mStar ∉ shiftedRemainingCS pop I C t ω} =
      P.real {ω | ∃ t ∈ Finset.Icc 1 N, pop.mStar ∉ C t ω} := by
  congr 1; ext ω; simp only [mem_ofPred_eq, worRemMean_succ_mem_shiftedRemainingCS_iff]

/-- **Coverage guarantee for `shiftedRemainingCS`**: any `(1 - δ)`-CS `C` for `pop.mStar` yields
a time-uniform `(1 - δ)`-CS for `worRemMean pop I (t + 1) ω pop.mStar`. -/
theorem shiftedRemainingCS_coverage_prob_le {N : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} (pop : AuditPopulation N) (I : ℕ → Ω → Fin N)
    (C : ℕ → Ω → Set ℝ) {δ : ℝ} (hCS : IsAuditConfidenceSeq ℱ P N C pop.mStar δ) :
    (∀ t ∈ Finset.Icc 1 N, MeasurableSet[ℱ t]
        {ω | worRemMean pop I (t + 1) ω pop.mStar ∈ shiftedRemainingCS pop I C t ω}) ∧
      P.real {ω | ∃ t ∈ Finset.Icc 1 N,
        worRemMean pop I (t + 1) ω pop.mStar ∉ shiftedRemainingCS pop I C t ω} ≤ δ :=
  ⟨shiftedRemainingCS_measurableSet pop I C hCS.1,
    (shiftedRemainingCS_miscoverage_prob_eq P pop I C).symm ▸ hCS.measureReal_exists_notMem_le⟩

/-- **Exact width preservation**:
`setWidth (shiftedRemainingCS pop I C t ω) = setWidth (C t ω)`. -/
theorem setWidth_shiftedRemainingCS {N : ℕ} {Ω : Type*} (pop : AuditPopulation N)
    (I : ℕ → Ω → Fin N) (C : ℕ → Ω → Set ℝ) (t : ℕ) (ω : Ω) :
    setWidth (shiftedRemainingCS pop I C t ω) = setWidth (C t ω) := by
  let f : ℝ → ℝ := fun x ↦ x - auditedFrac pop I t ω
  have hf : Isometry f := isometry_iff_dist_eq.mpr fun x y ↦ by
    simp only [f, Real.dist_eq, sub_sub_sub_cancel_right]
  have himg : f '' C t ω = shiftedRemainingCS pop I C t ω := Set.ext fun x ↦ by
    simp only [Set.mem_image, f, mem_shiftedRemainingCS_iff]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ by subst hyx; simpa,
      fun hx ↦ ⟨x + auditedFrac pop I t ω, hx, add_sub_cancel_right _ _⟩⟩
  rw [← himg, setWidth_def, setWidth_def]; exact hf.diam_image (C t ω)

end

end Papers.arxiv_2305_06884
