module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dimitrios Los and Thomas Sauerwald, "Balanced Allocations in Batches: The Tower of Two Choices",
arXiv:2302.04399 (v1), https://arxiv.org/abs/2302.04399 (SPAA 2023,
https://doi.org/10.1145/3558481.3591088). Original paper copyright (c) 2023 Dimitrios Los and
Thomas Sauerwald, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2302_04399.BatchedDisintegration
public import Papers.arxiv_2302_04399.HyperbolicPotential

/-!
# Section 3: Weak `O(√(b / n) · log n)` Gap Bounds

This module formalizes Section 3 ("Warm-up: `O(√(b/n) · log n)` Gap", lines 423–603) of
Dimitrios Los and Thomas Sauerwald, *Balanced Allocations in Batches: The Tower of Two Choices*
(`arXiv:2302.04399v1`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2302.04399».exp_le_one_add_add_sq_of_le_one`,
  `Papers.«arxiv-2302.04399».batchMeasure_exp_phiBin_le`,
  `Papers.«arxiv-2302.04399».batchMeasure_exp_psiBin_le`: elementary exponential and single-batch
  MGF upper bounds for `Finite-MGF(ζ, S)` weight distributions.
* `Papers.«arxiv-2302.04399».condExp_partialBatch_phiBin_le`,
  `Papers.«arxiv-2302.04399».condExp_partialBatch_psiBin_le`,
  `Papers.«arxiv-2302.04399».condExp_partialBatch_phiPotential_le`,
  `Papers.«arxiv-2302.04399».condExp_partialBatch_psiPotential_le`,
  `Papers.«arxiv-2302.04399».condExp_batch_phiPotential_le`,
  `Papers.«arxiv-2302.04399».condExp_batch_psiPotential_le`: conditional expectation bounds over
  partial and full batches conditioned on `allocFiltration (k * b)`.
* `Papers.«arxiv-2302.04399».lem_herd_batching_pot_changes`,
  `Papers.«arxiv-2302.04399».weak_drift_expectation_general`: Lemma 3.4 and a general-`K`
  uniform expectation bound valid for all `n ≥ 1` and `b ≥ 1`.
* `Papers.«arxiv-2302.04399».thm_herd_weak_gap_bound`,
  `Papers.«arxiv-2302.04399».cor_weak_bound`,
  `Papers.«arxiv-2302.04399».thm_herd_weak_gap_bound_tieBroken`,
  `Papers.«arxiv-2302.04399».cor_weak_bound_tieBroken`: Theorem 3.1, Corollary 3.2, and
  Remark 3.5 (random tie-breaking extension).
* `Papers.«arxiv-2302.04399».satisfiesC3_min_prob_lt_inv_sq_counterexample`: counterexample
  showing that `SatisfiesC3 p C` with `C ∈ (1, 1.9)` does not imply `p_i ≥ 1 / n ^ 2`.

## Source correspondence

* `main.tex`, Lemma 3.4 (`\label{lem:herd_batching_pot_changes}`,
  lines 481–576): `lem_herd_batching_pot_changes`.
* `main.tex`, Theorem 3.1 (`\label{thm:herd_weak_gap_bound}`,
  lines 427–433 and 585–602): `thm_herd_weak_gap_bound`.
* `main.tex`, Corollary 3.2 (`\label{cor:weak_bound}`,
  lines 438–443): `cor_weak_bound`.
* `main.tex`, Remark 3.5 (lines 581–583):
  `thm_herd_weak_gap_bound_tieBroken`, `cor_weak_bound_tieBroken`.

## Formalization notes

* In the proof of Lemma 3.4 (`main.tex`, lines 515 and 556), the paper invokes `p_i ≥ 1 / n ^ 2`
  from Condition `C₃` with `C ∈ (1, 1.9)` to bound `(1 - p_i) / n ^ 2 ≤ p_i`. This intermediate
  inequality fails even for `n = 2` and `C = 1.8 ∈ (1, 1.9)` (see
  `satisfiesC3_min_prob_lt_inv_sq_counterexample`). We instead bound
  `p_i + (1 - p_i) / n ^ 2 ≤ C / n + 1 / n ^ 2 ≤ 2 * C / n`, which is valid for all `n ≥ 1`
  and all `C > 1` (covering `C = 1 + β = 2` when `S = b / (4n)` in Corollary 3.2).
* In the proof of Theorem 3.1 (`main.tex`, line 586), the paper writes `ε ≤ C - 1`; when
  `δ * n < 1` and `n ≥ 2`, Conditions `C₁` and `C₃` only imply `ε * δ ≤ C - 1`, which suffices
  for `γ ≤ n / (2 * (C - 1) * b)`. At line 600, `log(8c/δ) + 3 log n ≤ 4 log n` requires large
  `n`; taking `k(δ) = 40 * (log(8 * c(δ) / δ) / log 2 + 3) / δ` makes Theorem 3.1 hold for all
  `n ≥ 1`.
-/

public noncomputable section

namespace Papers.arxiv_2302_04399

open Finset MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators

/-! ### 1. Elementary Exponential and Single-Batch MGF Bounds -/

/-- For every `x ≤ 1`, `exp x ≤ 1 + x + x ^ 2` (Section 3, line 535). -/
theorem exp_le_one_add_add_sq_of_le_one {x : ℝ} (hx : x ≤ 1) :
    Real.exp x ≤ 1 + x + x ^ 2 := by
  rcases le_or_gt x (-1) with hx_lo | hx_lo
  · have hexp : Real.exp x ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hsq : 0 ≤ x * (1 + x) :=
      mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    linarith
  · have habs : |x| ≤ 1 := abs_le.mpr ⟨hx_lo.le, hx⟩
    have h := (abs_sub_le_iff.mp (Real.abs_exp_sub_one_sub_id_le habs)).1
    linarith

private lemma isFiniteMgfDist_integrable_pos_neg {n : ℕ} (hn : 0 < n)
    {μ : Measure ℝ} {ζ S γ : ℝ} (hμ : IsFiniteMgfDist μ ζ S)
    (hγ0 : 0 < γ) (hγ_lt : γ < min (ζ / 2) 1) :
    Integrable (fun w : ℝ ↦ Real.exp (γ * (1 - 1 / (n : ℝ)) * w)) μ ∧
    Integrable (fun w : ℝ ↦ Real.exp (-γ / (n : ℝ) * w)) μ ∧
    Integrable (fun w : ℝ ↦ Real.exp (-γ * (1 - 1 / (n : ℝ)) * w)) μ ∧
    Integrable (fun w : ℝ ↦ Real.exp (-(-γ) / (n : ℝ) * w)) μ := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hinv_pos : 0 ≤ 1 / (n : ℝ) := by positivity
  have hinv_le : 1 / (n : ℝ) ≤ 1 := div_le_one_of_le₀ hn1 hn_pos.le
  have hγ_mem : γ ∈ Set.Ioo 0 (min (ζ / 2) 1) := ⟨hγ0, hγ_lt⟩
  have h1 := (hμ.2.2 γ hγ_mem (1 - 1 / (n : ℝ)) ⟨by linarith, by linarith⟩).1
  have h2 := (hμ.2.2 γ hγ_mem (-(1 / (n : ℝ))) ⟨by linarith, by linarith⟩).1
  have h3 := (hμ.2.2 γ hγ_mem (-(1 - 1 / (n : ℝ))) ⟨by linarith, by linarith⟩).1
  have h4 := (hμ.2.2 γ hγ_mem (1 / (n : ℝ)) ⟨by linarith, hinv_le⟩).1
  refine ⟨h1, ?_, ?_, ?_⟩
  · simpa only [show ∀ w : ℝ, -γ / (n : ℝ) * w = γ * -(1 / (n : ℝ)) * w from
      fun w ↦ by ring] using h2
  · simpa only [show ∀ w : ℝ, -γ * (1 - 1 / (n : ℝ)) * w =
      γ * -(1 - 1 / (n : ℝ)) * w from fun w ↦ by ring] using h3
  · simpa only [show ∀ w : ℝ, -(-γ) / (n : ℝ) * w = γ * (1 / (n : ℝ)) * w from
      fun w ↦ by ring] using h4

private lemma batchMeasure_exp_signed_bin_le {n b : ℕ} (hn : 0 < n) {μ : Measure ℝ}
    {ζ S C γ s : ℝ} (hμ : IsFiniteMgfDist μ ζ S) {p : Fin n → ℝ} (hp : IsProbVec p)
    (hC2 : SatisfiesC2 p C) {r : ℕ} (hr : r ≤ b) (hγ0 : 0 < γ) (hγ_lt : γ < min (ζ / 2) 1)
    (hs : s = 1 ∨ s = -1) (y : Fin n → ℝ) (i : Fin n) :
    (∫ z : Fin b → BatchStepSpace,
      Real.exp (s * γ * batchRawUpdate y
        (fun l : Fin b ↦ sampleBin hn p (z l).1) (fun l : Fin b ↦ (z l).2) r i)
      ∂batchMeasure b μ) ≤
      Real.exp (s * γ * y i) *
        (1 + s * (p i - 1 / (n : ℝ)) * γ + (2 * C / (n : ℝ)) * S * γ ^ 2) ^ r := by
  have : IsProbabilityMeasure μ := hμ.1.1
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hinv_nn : 0 ≤ 1 / (n : ℝ) := by positivity
  have hinv_le : 1 / (n : ℝ) ≤ 1 := div_le_one_of_le₀ hn1 hn_pos.le
  have hS1 : 1 ≤ S := (le_max_left 1 (1 / ζ)).trans hμ.2.1
  have hS_pos : 0 < S := by linarith
  have hs_sq : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hκ1_mem : s * (1 - 1 / (n : ℝ)) ∈ Set.Icc (-1 : ℝ) 1 := by
    have h0 : 0 ≤ 1 - 1 / (n : ℝ) := by linarith
    have h1 : 1 - 1 / (n : ℝ) ≤ 1 := by linarith
    rcases hs with rfl | rfl <;> constructor <;> linarith
  have hκ2_mem : -(s / (n : ℝ)) ∈ Set.Icc (-1 : ℝ) 1 := by
    rcases hs with rfl | rfl
    · constructor <;> linarith
    · rw [neg_div, neg_neg]; constructor <;> linarith
  have hpos := hμ.2.2 γ ⟨hγ0, hγ_lt⟩ (s * (1 - 1 / (n : ℝ))) hκ1_mem
  have hneg := hμ.2.2 γ ⟨hγ0, hγ_lt⟩ (-(s / (n : ℝ))) hκ2_mem
  have heq_pos : (fun w : ℝ ↦ Real.exp (s * γ * (1 - 1 / (n : ℝ)) * w)) =
      fun w : ℝ ↦ Real.exp (γ * (s * (1 - 1 / (n : ℝ))) * w) :=
    funext fun w ↦ congrArg Real.exp (by ring)
  have heq_neg : (fun w : ℝ ↦ Real.exp (-(s * γ) / (n : ℝ) * w)) =
      fun w : ℝ ↦ Real.exp (γ * -(s / (n : ℝ)) * w) :=
    funext fun w ↦ congrArg Real.exp (by ring)
  have hint_pos : Integrable (fun w : ℝ ↦ Real.exp (s * γ * (1 - 1 / (n : ℝ)) * w)) μ := by
    simpa only [heq_pos] using hpos.1
  have hint_neg : Integrable (fun w : ℝ ↦ Real.exp (-(s * γ) / (n : ℝ) * w)) μ := by
    simpa only [heq_neg] using hneg.1
  rw [(integral_batch_exp_bin_update hn y hp hr (s * γ) i hint_pos hint_neg).2]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  set M_pos : ℝ := ∫ w : ℝ, Real.exp (s * γ * (1 - 1 / (n : ℝ)) * w) ∂μ
  set M_neg : ℝ := ∫ w : ℝ, Real.exp (-(s * γ) / (n : ℝ) * w) ∂μ
  have hM_pos_nn : 0 ≤ M_pos := integral_nonneg fun _ ↦ (Real.exp_pos _).le
  have hM_neg_nn : 0 ≤ M_neg := integral_nonneg fun _ ↦ (Real.exp_pos _).le
  have hM_pos_le : M_pos ≤ 1 + γ * (s * (1 - 1 / (n : ℝ))) + S * γ ^ 2 := by
    have h := hpos.2
    rw [← heq_pos] at h
    have hsq : (s * (1 - 1 / (n : ℝ))) ^ 2 ≤ 1 := by
      have h0 : 0 ≤ 1 - 1 / (n : ℝ) := by linarith
      have h1 : 1 - 1 / (n : ℝ) ≤ 1 := by linarith
      rw [mul_pow, hs_sq, one_mul]; nlinarith
    have hmul : S * γ ^ 2 * (s * (1 - 1 / (n : ℝ))) ^ 2 ≤ S * γ ^ 2 := by
      nlinarith [show 0 ≤ S * γ ^ 2 by positivity]
    linarith
  have hM_neg_le : M_neg ≤ 1 + γ * -(s / (n : ℝ)) + S * γ ^ 2 / (n : ℝ) ^ 2 := by
    have h := hneg.2
    rw [← heq_neg] at h
    have hsq : (-(s / (n : ℝ))) ^ 2 = 1 / (n : ℝ) ^ 2 := by
      rw [neg_sq, div_pow, hs_sq]
    rw [hsq] at h
    linarith [show S * γ ^ 2 * (1 / (n : ℝ) ^ 2) = S * γ ^ 2 / (n : ℝ) ^ 2 by ring]
  have hpi0 : 0 ≤ p i := hp.nonneg i
  have hpi1 : 0 ≤ 1 - p i := sub_nonneg.mpr (hp.le_one i)
  have hbase_nn : 0 ≤ p i * M_pos + (1 - p i) * M_neg :=
    add_nonneg (mul_nonneg hpi0 hM_pos_nn) (mul_nonneg hpi1 hM_neg_nn)
  have hbase_le_1 : p i * M_pos + (1 - p i) * M_neg ≤
      1 + s * (p i - 1 / (n : ℝ)) * γ + (p i + (1 - p i) / (n : ℝ) ^ 2) * S * γ ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hM_pos_le hpi0
    have h2 := mul_le_mul_of_nonneg_left hM_neg_le hpi1
    linarith [show p i * (1 + γ * (s * (1 - 1 / (n : ℝ))) + S * γ ^ 2) +
        (1 - p i) * (1 + γ * -(s / (n : ℝ)) + S * γ ^ 2 / (n : ℝ) ^ 2) =
      1 + s * (p i - 1 / (n : ℝ)) * γ + (p i + (1 - p i) / (n : ℝ) ^ 2) * S * γ ^ 2 by ring]
  have hquad_coeff : p i + (1 - p i) / (n : ℝ) ^ 2 ≤ 2 * C / (n : ℝ) := by
    have h1n2 : (1 - p i) / (n : ℝ) ^ 2 ≤ 1 / (n : ℝ) ^ 2 :=
      div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
    have h1n : 1 / (n : ℝ) ^ 2 ≤ 1 / (n : ℝ) := by
      rw [one_div, one_div, inv_le_inv₀ (sq_pos_of_pos hn_pos) hn_pos]; nlinarith
    have hCn : 1 / (n : ℝ) ≤ C / (n : ℝ) := div_le_div_of_nonneg_right hC2.1.le hn_pos.le
    linarith [hC2.2 i, show C / (n : ℝ) + C / (n : ℝ) = 2 * C / (n : ℝ) by ring]
  have hbase_le : p i * M_pos + (1 - p i) * M_neg ≤
      1 + s * (p i - 1 / (n : ℝ)) * γ + (2 * C / (n : ℝ)) * S * γ ^ 2 := by
    have hSγ2 : 0 ≤ S * γ ^ 2 := by positivity
    nlinarith [hbase_le_1, mul_le_mul_of_nonneg_right hquad_coeff hSγ2]
  exact pow_le_pow_left₀ hbase_nn hbase_le r

/-- Single-batch exponential moment upper bound for overload bin potential after `r ≤ b` balls
under `batchMeasure b μ` and Condition `C₂` (Section 3, equations (4) and (9)). -/
theorem batchMeasure_exp_phiBin_le {n b : ℕ} (hn : 0 < n) {μ : Measure ℝ} {ζ S C γ : ℝ}
    (hμ : IsFiniteMgfDist μ ζ S) {p : Fin n → ℝ} (hp : IsProbVec p) (hC2 : SatisfiesC2 p C)
    {r : ℕ} (hr : r ≤ b) (hγ0 : 0 < γ) (hγ_lt : γ < min (ζ / 2) 1)
    (y : Fin n → ℝ) (i : Fin n) :
    (∫ z : Fin b → BatchStepSpace,
      Real.exp (γ * batchRawUpdate y
        (fun l : Fin b ↦ sampleBin hn p (z l).1) (fun l : Fin b ↦ (z l).2) r i)
      ∂batchMeasure b μ) ≤
      Real.exp (γ * y i) *
        (1 + (p i - 1 / (n : ℝ)) * γ + (2 * C / (n : ℝ)) * S * γ ^ 2) ^ r := by
  simpa only [one_mul] using batchMeasure_exp_signed_bin_le hn hμ hp hC2 hr hγ0 hγ_lt
    (Or.inl rfl) y i

/-- Single-batch exponential moment upper bound for underload bin potential after `r ≤ b` balls
under `batchMeasure b μ` and Condition `C₂` (Section 3, equations (4) and (13)). -/
theorem batchMeasure_exp_psiBin_le {n b : ℕ} (hn : 0 < n) {μ : Measure ℝ} {ζ S C γ : ℝ}
    (hμ : IsFiniteMgfDist μ ζ S) {p : Fin n → ℝ} (hp : IsProbVec p) (hC2 : SatisfiesC2 p C)
    {r : ℕ} (hr : r ≤ b) (hγ0 : 0 < γ) (hγ_lt : γ < min (ζ / 2) 1)
    (y : Fin n → ℝ) (i : Fin n) :
    (∫ z : Fin b → BatchStepSpace,
      Real.exp (-γ * batchRawUpdate y
        (fun l : Fin b ↦ sampleBin hn p (z l).1) (fun l : Fin b ↦ (z l).2) r i)
      ∂batchMeasure b μ) ≤
      Real.exp (-γ * y i) *
        (1 + (1 / (n : ℝ) - p i) * γ + (2 * C / (n : ℝ)) * S * γ ^ 2) ^ r := by
  have h := batchMeasure_exp_signed_bin_le hn hμ hp hC2 hr hγ0 hγ_lt (Or.inr rfl) y i
  simpa only [show ∀ x : ℝ, (-1 : ℝ) * γ * x = -γ * x from fun x ↦ by ring,
    show (-1 : ℝ) * (p i - 1 / (n : ℝ)) * γ = (1 / (n : ℝ) - p i) * γ from by ring] using h

/-- Counterexample refuting the intermediate claim `p_i ≥ 1 / n ^ 2` at `main.tex:515`:
at `n = 2` and `C = 1.8 ∈ (1, 1.9)`, `p = (0.1, 0.9)` satisfies `IsProbVec p` and
`SatisfiesC3 p 1.8`, yet `p 0 = 0.1 < 0.25 = 1 / 2 ^ 2`. -/
theorem satisfiesC3_min_prob_lt_inv_sq_counterexample :
    let p : Fin 2 → ℝ := ![1 / 10, 9 / 10]
    let C : ℝ := 9 / 5
    1 < C ∧ C < 19 / 10 ∧ IsProbVec p ∧ SatisfiesC3 p C ∧ p 0 < 1 / ((2 : ℝ) ^ 2) := by
  intro p C
  refine ⟨by norm_num [C], by norm_num [C], ⟨fun i ↦ ?_, ?_⟩, ⟨by norm_num [C], fun i ↦ ?_⟩, ?_⟩
  · fin_cases i <;> norm_num [p]
  · simp [p, Fin.sum_univ_two]; norm_num
  · fin_cases i <;> norm_num [p, C]
  · norm_num [p]

/-! ### 2. Integrability and Conditional Batch Potential Bounds -/

/-- Exponential integrability of `gammaPotential γ (batchSortedLoad ... k)` under `IsFiniteMgfDist`
for `γ ∈ (0, min (ζ / 2) 1)`. -/
theorem integrable_gammaPotential_batchSortedLoad_of_isFiniteMgfDist {n b : ℕ} (hn : 0 < n)
    {μ : Measure ℝ} {ζ S γ : ℝ} (hμ : IsFiniteMgfDist μ ζ S)
    {policy : ℕ → AllocTraj → Fin n → ℝ} (hpol : IsAdaptiveBatchPolicy b policy)
    (hγ0 : 0 < γ) (hγ_lt : γ < min (ζ / 2) 1) (k : ℕ) :
    Integrable (fun ω ↦ gammaPotential γ (batchSortedLoad hn b policy k ω))
      (allocMeasure μ) := by
  have : IsProbabilityMeasure μ := hμ.1.1
  rcases isFiniteMgfDist_integrable_pos_neg hn hμ hγ0 hγ_lt with ⟨hp1, hn1, hp2, hn2⟩
  simp only [gammaPotential_eq_add, phiPotential_eq_sum_phiBin, psiPotential_eq_sum_psiBin]
  exact (integrable_finsetSum _ fun i _ ↦
      integrable_exp_mul_batchSortedLoad hn hpol γ hp1 hn1 k i).add
    (integrable_finsetSum _ fun i _ ↦
      integrable_exp_mul_batchSortedLoad hn hpol (-γ) hp2 hn2 k i)

/-- Exponential integrability of `gammaPotential γ (stepSortedLoad ... t)` under `IsFiniteMgfDist`
for `γ ∈ (0, min (ζ / 2) 1)`. -/
theorem integrable_gammaPotential_stepSortedLoad_of_isFiniteMgfDist {n b : ℕ} (hn : 0 < n)
    {μ : Measure ℝ} {ζ S γ : ℝ} (hμ : IsFiniteMgfDist μ ζ S)
    {policy : ℕ → AllocTraj → Fin n → ℝ} (hpol : IsAdaptiveBatchPolicy b policy)
    (hγ0 : 0 < γ) (hγ_lt : γ < min (ζ / 2) 1) (t : ℕ) :
    Integrable (fun ω ↦ gammaPotential γ (stepSortedLoad hn b policy t ω))
      (allocMeasure μ) := by
  have : IsProbabilityMeasure μ := hμ.1.1
  rcases isFiniteMgfDist_integrable_pos_neg hn hμ hγ0 hγ_lt with ⟨hp1, hn1, hp2, hn2⟩
  simp only [gammaPotential_eq_add, phiPotential_eq_sum_phiBin, psiPotential_eq_sum_psiBin]
  exact (integrable_finsetSum _ fun i _ ↦
      integrable_exp_mul_stepSortedLoad hn hpol γ hp1 hn1 t i).add
    (integrable_finsetSum _ fun i _ ↦
      integrable_exp_mul_stepSortedLoad hn hpol (-γ) hp2 hn2 t i)

private lemma measurable_batchRawUpdate_exp {n b : ℕ} (hn : 0 < n)
    {policy : ℕ → AllocTraj → Fin n → ℝ}
    (hpol_meas : ∀ j : ℕ, Measurable[allocFiltration (j * b)] (policy j))
    (k r : ℕ) (θ : ℝ) (i : Fin n) :
    Measurable[(allocFiltration (k * b)).prod inferInstance]
      (Function.uncurry fun ω (z : Fin b → BatchStepSpace) ↦
        Real.exp (θ * batchRawUpdate (batchSortedLoad hn b policy k ω)
          (fun l : Fin b ↦ sampleBin hn (policy k ω) (z l).1) (fun l : Fin b ↦ (z l).2) r i)) := by
  let mF :=
    (allocFiltration (k * b)).prod (inferInstance : MeasurableSpace (Fin b → BatchStepSpace))
  have hfst : Measurable[mF, allocFiltration (k * b)] Prod.fst :=
    @measurable_fst _ _ (allocFiltration (k * b)) _
  have hsnd : Measurable[mF, inferInstance]
      (Prod.snd : AllocTraj × (Fin b → BatchStepSpace) → Fin b → BatchStepSpace) :=
    @measurable_snd _ _ (allocFiltration (k * b)) _
  have hY : Measurable[mF] (fun q ↦ batchSortedLoad hn b policy k q.1 i) := fun _ hs ↦
    hfst (((measurable_pi_apply i).comp (measurable_batchSortedLoad hn b hpol_meas k)) hs)
  have hP : Measurable[mF] (fun q ↦ policy k q.1) := fun _ hs ↦ hfst ((hpol_meas k) hs)
  have hsum : Measurable[mF] (fun q ↦ ∑ l ∈ Finset.univ.filter (fun l : Fin b ↦ (l : ℕ) < r),
      ((if sampleBin hn (policy k q.1) (q.2 l).1 = i then (q.2 l).2 else 0) -
        (q.2 l).2 / (n : ℝ))) := by
    refine Finset.measurable_sum _ fun l _ ↦ ?_
    have hpl : Measurable[mF] (fun q ↦ q.2 l) := fun _ hs ↦ hsnd ((measurable_pi_apply l) hs)
    have hu : Measurable[mF] (fun q ↦ (q.2 l).1) := fun _ hs ↦ hpl (measurable_fst hs)
    have hw : Measurable[mF] (fun q ↦ (q.2 l).2) := fun _ hs ↦ hpl (measurable_snd hs)
    have hbin : Measurable[mF] (fun q ↦ sampleBin hn (policy k q.1) (q.2 l).1) :=
      fun _ hs ↦ (hP.prodMk hu) ((measurable_uncurry_sampleBin hn) hs)
    exact (Measurable.ite (hbin (measurableSet_singleton i)) hw measurable_const).sub
      (hw.div_const _)
  have heq : (Function.uncurry fun ω (z : Fin b → BatchStepSpace) ↦
      θ * batchRawUpdate (batchSortedLoad hn b policy k ω)
        (fun l : Fin b ↦ sampleBin hn (policy k ω) (z l).1) (fun l : Fin b ↦ (z l).2) r i) =
      fun q ↦ θ * (batchSortedLoad hn b policy k q.1 i +
        ∑ l ∈ Finset.univ.filter (fun l : Fin b ↦ (l : ℕ) < r),
          ((if sampleBin hn (policy k q.1) (q.2 l).1 = i then (q.2 l).2 else 0) -
            (q.2 l).2 / (n : ℝ))) := by
    funext q; exact congrArg (fun t ↦ θ * t) (batchRawUpdate_apply _ _ _ _ _)
  exact Real.measurable_exp.comp ((heq ▸ measurable_const.mul (hY.add hsum)) : Measurable[mF] _)

private lemma integrable_batchRawUpdate_exp {n b : ℕ} (hn : 0 < n) {μ : Measure ℝ}
    [IsProbabilityMeasure μ] {policy : ℕ → AllocTraj → Fin n → ℝ}
    (hpol : IsAdaptiveBatchPolicy b policy) (k : ℕ) {r : ℕ} (hr : r ≤ b) (θ : ℝ) (i : Fin n)
    (hint_pos : Integrable (fun w : ℝ ↦ Real.exp (θ * (1 - 1 / (n : ℝ)) * w)) μ)
    (hint_neg : Integrable (fun w : ℝ ↦ Real.exp (-θ / (n : ℝ) * w)) μ)
    (hk_int : Integrable (fun ω ↦ Real.exp (θ * batchSortedLoad hn b policy k ω i))
      (allocMeasure μ)) :
    Integrable
      (fun ω ↦ Real.exp (θ * batchRawUpdate (batchSortedLoad hn b policy k ω)
        (fun l : Fin b ↦ sampleBin hn (policy k ω) (batchDraw b k ω l).1)
        (fun l : Fin b ↦ (batchDraw b k ω l).2) r i))
      (allocMeasure μ) := by
  let M_pos := ∫ w : ℝ, Real.exp (θ * (1 - 1 / (n : ℝ)) * w) ∂μ
  let M_neg := ∫ w : ℝ, Real.exp (-θ / (n : ℝ) * w) ∂μ
  have hM_pos_nn : 0 ≤ M_pos := integral_nonneg fun _ ↦ (Real.exp_pos _).le
  have hM_neg_nn : 0 ≤ M_neg := integral_nonneg fun _ ↦ (Real.exp_pos _).le
  let M := max M_pos M_neg
  refine integrable_windowDraw_of_bound (measurable_batchRawUpdate_exp hn hpol.1 k r θ i)
    (fun ω ↦ (integral_batch_exp_bin_update hn (batchSortedLoad hn b policy k ω)
      (hpol.2 k ω) hr θ i hint_pos hint_neg).1)
    (hk_int.const_mul (M ^ r)) fun ω ↦ ?_
  have habs : (fun z : Fin b → BatchStepSpace ↦
      |Real.exp (θ * batchRawUpdate (batchSortedLoad hn b policy k ω)
        (fun l : Fin b ↦ sampleBin hn (policy k ω) (z l).1) (fun l : Fin b ↦ (z l).2) r i)|) =
      fun z ↦ Real.exp (θ * batchRawUpdate (batchSortedLoad hn b policy k ω)
        (fun l : Fin b ↦ sampleBin hn (policy k ω) (z l).1) (fun l : Fin b ↦ (z l).2) r i) :=
    funext fun _ ↦ abs_of_pos (Real.exp_pos _)
  rw [habs, (integral_batch_exp_bin_update hn (batchSortedLoad hn b policy k ω)
    (hpol.2 k ω) hr θ i hint_pos hint_neg).2]
  have hp0 : 0 ≤ policy k ω i := (hpol.2 k ω).nonneg i
  have hp1 : 0 ≤ 1 - policy k ω i := sub_nonneg.mpr ((hpol.2 k ω).le_one i)
  have hconv : policy k ω i * M_pos + (1 - policy k ω i) * M_neg ≤ M := by
    linarith [mul_le_mul_of_nonneg_left (le_max_left M_pos M_neg) hp0,
      mul_le_mul_of_nonneg_left (le_max_right M_pos M_neg) hp1]
  have hbase_nn : 0 ≤ policy k ω i * M_pos + (1 - policy k ω i) * M_neg :=
    add_nonneg (mul_nonneg hp0 hM_pos_nn) (mul_nonneg hp1 hM_neg_nn)
  rw [mul_comm (M ^ r)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hbase_nn hconv r) (Real.exp_pos _).le

private lemma isFiniteMgfDist_integrable_signed {n : ℕ} (hn : 0 < n)
    {μ : Measure ℝ} {ζ S γ s : ℝ} (hμ : IsFiniteMgfDist μ ζ S)
    (hγ0 : 0 < γ) (hγ_lt : γ < min (ζ / 2) 1) (hs : s = 1 ∨ s = -1) :
    Integrable (fun w : ℝ ↦ Real.exp (s * γ * (1 - 1 / (n : ℝ)) * w)) μ ∧
    Integrable (fun w : ℝ ↦ Real.exp (-(s * γ) / (n : ℝ) * w)) μ := by
  rcases isFiniteMgfDist_integrable_pos_neg hn hμ hγ0 hγ_lt with ⟨hp1, hn1, hp2, hn2⟩
  rcases hs with rfl | rfl
  · exact ⟨by simpa only [one_mul] using hp1, by simpa only [one_mul] using hn1⟩
  · refine ⟨?_, ?_⟩
    · rwa [show (fun w : ℝ ↦ Real.exp (-1 * γ * (1 - 1 / (n : ℝ)) * w)) =
        fun w : ℝ ↦ Real.exp (-γ * (1 - 1 / (n : ℝ)) * w) from funext fun w ↦ by congr 1; ring]
    · rwa [show (fun w : ℝ ↦ Real.exp (-(-1 * γ) / (n : ℝ) * w)) =
        fun w : ℝ ↦ Real.exp (-(-γ) / (n : ℝ) * w) from funext fun w ↦ by congr 1; ring]

private lemma condExp_partialBatch_signed_bin_le {n b : ℕ} (hn : 0 < n) {μ : Measure ℝ}
    {ζ S C γ s : ℝ} (hμ : IsFiniteMgfDist μ ζ S) {policy : ℕ → AllocTraj → Fin n → ℝ}
    (hpol : IsAdaptiveBatchPolicy b policy) (k : ℕ) (hC2 : ∀ ω, SatisfiesC2 (policy k ω) C)
    {r : ℕ} (hr : r ≤ b) (hγ0 : 0 < γ) (hγ_lt : γ < min (ζ / 2) 1)
    (hs : s = 1 ∨ s = -1) (i : Fin n) :
    (allocMeasure μ)[fun ω ↦
        Real.exp (s * γ * batchRawUpdate (batchSortedLoad hn b policy k ω)
          (fun l : Fin b ↦ sampleBin hn (policy k ω) (batchDraw b k ω l).1)
          (fun l : Fin b ↦ (batchDraw b k ω l).2) r i) |
      allocFiltration (k * b)] ≤ᵐ[allocMeasure μ]
      fun ω ↦
        Real.exp (s * γ * batchSortedLoad hn b policy k ω i) *
          (1 + s * (policy k ω i - 1 / (n : ℝ)) * γ + (2 * C / (n : ℝ)) * S * γ ^ 2) ^ r := by
  have : IsProbabilityMeasure μ := hμ.1.1
  rcases isFiniteMgfDist_integrable_signed hn hμ hγ0 hγ_lt hs with ⟨hp, hn'⟩
  have hF_meas := measurable_batchRawUpdate_exp hn hpol.1 k r (s * γ) i
  have hk_int := integrable_exp_mul_batchSortedLoad hn hpol (s * γ) hp hn' k i
  have hF_int := integrable_batchRawUpdate_exp hn hpol k hr (s * γ) i hp hn' hk_int
  refine (condExp_batch_eq_integral hF_meas hF_int).mono fun ω hω ↦ ?_
  dsimp only at hω; rw [hω]
  exact batchMeasure_exp_signed_bin_le hn hμ (hpol.2 k ω) (hC2 ω) hr hγ0 hγ_lt hs _ i

/-- Per-bin conditional exponential moment bound for `Φ_i` after `r ≤ b` balls of batch `k`
conditioned on `allocFiltration (k * b)` (Section 3, equation (4); Section 4.1). -/
theorem condExp_partialBatch_phiBin_le {n b : ℕ} (hn : 0 < n) {μ : Measure ℝ} {ζ S C γ : ℝ}
    (hμ : IsFiniteMgfDist μ ζ S) {policy : ℕ → AllocTraj → Fin n → ℝ}
    (hpol : IsAdaptiveBatchPolicy b policy) (k : ℕ) (hC2 : ∀ ω, SatisfiesC2 (policy k ω) C)
    {r : ℕ} (hr : r ≤ b) (hγ0 : 0 < γ) (hγ_lt : γ < min (ζ / 2) 1) (i : Fin n) :
    (allocMeasure μ)[fun ω ↦
        Real.exp (γ * batchRawUpdate (batchSortedLoad hn b policy k ω)
          (fun l : Fin b ↦ sampleBin hn (policy k ω) (batchDraw b k ω l).1)
          (fun l : Fin b ↦ (batchDraw b k ω l).2) r i) |
      allocFiltration (k * b)] ≤ᵐ[allocMeasure μ]
      fun ω ↦
        phiBin γ (batchSortedLoad hn b policy k ω) i *
          (1 + (policy k ω i - 1 / (n : ℝ)) * γ + (2 * C / (n : ℝ)) * S * γ ^ 2) ^ r := by
  simpa only [phiBin_apply, one_mul] using
    condExp_partialBatch_signed_bin_le hn hμ hpol k hC2 hr hγ0 hγ_lt (Or.inl rfl) i

/-- Per-bin conditional exponential moment bound for `Ψ_i` after `r ≤ b` balls of batch `k`
conditioned on `allocFiltration (k * b)` (Section 3, equation (13); Section 4.1). -/
theorem condExp_partialBatch_psiBin_le {n b : ℕ} (hn : 0 < n) {μ : Measure ℝ} {ζ S C γ : ℝ}
    (hμ : IsFiniteMgfDist μ ζ S) {policy : ℕ → AllocTraj → Fin n → ℝ}
    (hpol : IsAdaptiveBatchPolicy b policy) (k : ℕ) (hC2 : ∀ ω, SatisfiesC2 (policy k ω) C)
    {r : ℕ} (hr : r ≤ b) (hγ0 : 0 < γ) (hγ_lt : γ < min (ζ / 2) 1) (i : Fin n) :
    (allocMeasure μ)[fun ω ↦
        Real.exp (-γ * batchRawUpdate (batchSortedLoad hn b policy k ω)
          (fun l : Fin b ↦ sampleBin hn (policy k ω) (batchDraw b k ω l).1)
          (fun l : Fin b ↦ (batchDraw b k ω l).2) r i) |
      allocFiltration (k * b)] ≤ᵐ[allocMeasure μ]
      fun ω ↦
        psiBin γ (batchSortedLoad hn b policy k ω) i *
          (1 + (1 / (n : ℝ) - policy k ω i) * γ + (2 * C / (n : ℝ)) * S * γ ^ 2) ^ r := by
  have hL : (fun ω ↦ Real.exp (-γ * batchRawUpdate (batchSortedLoad hn b policy k ω)
      (fun l : Fin b ↦ sampleBin hn (policy k ω) (batchDraw b k ω l).1)
      (fun l : Fin b ↦ (batchDraw b k ω l).2) r i)) =
      fun ω ↦ Real.exp (-1 * γ * batchRawUpdate (batchSortedLoad hn b policy k ω)
        (fun l : Fin b ↦ sampleBin hn (policy k ω) (batchDraw b k ω l).1)
        (fun l : Fin b ↦ (batchDraw b k ω l).2) r i) :=
    funext fun _ ↦ congrArg Real.exp (by ring)
  rw [hL]
  refine (condExp_partialBatch_signed_bin_le hn hμ hpol k hC2 hr hγ0 hγ_lt (Or.inr rfl) i).mono
    fun ω hω ↦ hω.trans_eq (by
      dsimp only; rw [psiBin_apply]; congr 1 <;> [congr 1; congr 1] <;> ring)

private lemma condExp_partialBatch_sum_exp_le {n b : ℕ} (hn : 0 < n) {μ : Measure ℝ}
    {ζ S C γ s : ℝ} (hμ : IsFiniteMgfDist μ ζ S) {policy : ℕ → AllocTraj → Fin n → ℝ}
    (hpol : IsAdaptiveBatchPolicy b policy) (k : ℕ) (hC2 : ∀ ω, SatisfiesC2 (policy k ω) C)
    {r : ℕ} (hr : r ≤ b) (hγ0 : 0 < γ) (hγ_lt : γ < min (ζ / 2) 1) (hs : s = 1 ∨ s = -1) :
    (allocMeasure μ)[fun ω ↦ ∑ i : Fin n,
        Real.exp (s * γ * batchRawUpdate (batchSortedLoad hn b policy k ω)
          (fun l : Fin b ↦ sampleBin hn (policy k ω) (batchDraw b k ω l).1)
          (fun l : Fin b ↦ (batchDraw b k ω l).2) r i) |
      allocFiltration (k * b)] ≤ᵐ[allocMeasure μ]
      fun ω ↦ ∑ i : Fin n,
        Real.exp (s * γ * batchSortedLoad hn b policy k ω i) *
          (1 + s * (policy k ω i - 1 / (n : ℝ)) * γ + (2 * C / (n : ℝ)) * S * γ ^ 2) ^ r := by
  have : IsProbabilityMeasure μ := hμ.1.1
  rcases isFiniteMgfDist_integrable_signed hn hμ hγ0 hγ_lt hs with ⟨hp, hn'⟩
  have hint : ∀ i : Fin n, Integrable (fun ω ↦
      Real.exp (s * γ * batchRawUpdate (batchSortedLoad hn b policy k ω)
        (fun l : Fin b ↦ sampleBin hn (policy k ω) (batchDraw b k ω l).1)
        (fun l : Fin b ↦ (batchDraw b k ω l).2) r i)) (allocMeasure μ) := fun i ↦
    integrable_batchRawUpdate_exp hn hpol k hr (s * γ) i hp hn'
      (integrable_exp_mul_batchSortedLoad hn hpol (s * γ) hp hn' k i)
  have heq : (fun ω ↦ ∑ i : Fin n,
        Real.exp (s * γ * batchRawUpdate (batchSortedLoad hn b policy k ω)
          (fun l : Fin b ↦ sampleBin hn (policy k ω) (batchDraw b k ω l).1)
          (fun l : Fin b ↦ (batchDraw b k ω l).2) r i)) =
      ∑ i : Fin n, fun ω ↦
        Real.exp (s * γ * batchRawUpdate (batchSortedLoad hn b policy k ω)
          (fun l : Fin b ↦ sampleBin hn (policy k ω) (batchDraw b k ω l).1)
          (fun l : Fin b ↦ (batchDraw b k ω l).2) r i) := by
    funext ω; rw [Finset.sum_apply]
  have hsum := condExp_finsetSum (μ := allocMeasure μ) (s := (Finset.univ : Finset (Fin n)))
    (fun i _ ↦ hint i) (allocFiltration (k * b))
  have hbin := ae_all_iff.mpr fun i ↦
    condExp_partialBatch_signed_bin_le hn hμ hpol k hC2 hr hγ0 hγ_lt hs i
  rw [heq]
  filter_upwards [hsum, hbin] with ω hω_sum hω_bin
  rw [hω_sum, Finset.sum_apply]
  exact Finset.sum_le_sum fun i _ ↦ hω_bin i

/-- Conditional expectation bound for `Φ(γ)(stepSortedLoad ... (k * b + r))` given
`allocFiltration (k * b)` for `r ≤ b` (used in Section 4.1, `lem:gamma_continuous`). -/
theorem condExp_partialBatch_phiPotential_le {n b : ℕ} (hn : 0 < n) {μ : Measure ℝ}
    {ζ S C γ : ℝ} (hμ : IsFiniteMgfDist μ ζ S) {policy : ℕ → AllocTraj → Fin n → ℝ}
    (hpol : IsAdaptiveBatchPolicy b policy) (k : ℕ) (hC2 : ∀ ω, SatisfiesC2 (policy k ω) C)
    {r : ℕ} (hr : r ≤ b) (hγ0 : 0 < γ) (hγ_lt : γ < min (ζ / 2) 1) :
    (allocMeasure μ)[fun ω ↦ phiPotential γ (stepSortedLoad hn b policy (k * b + r) ω) |
      allocFiltration (k * b)] ≤ᵐ[allocMeasure μ]
      fun ω ↦ ∑ i : Fin n,
        phiBin γ (batchSortedLoad hn b policy k ω) i *
          (1 + (policy k ω i - 1 / (n : ℝ)) * γ + (2 * C / (n : ℝ)) * S * γ ^ 2) ^ r := by
  have heq : (fun ω ↦ phiPotential γ (stepSortedLoad hn b policy (k * b + r) ω)) =
      fun ω ↦ ∑ i : Fin n,
        Real.exp (1 * γ * batchRawUpdate (batchSortedLoad hn b policy k ω)
          (fun l : Fin b ↦ sampleBin hn (policy k ω) (batchDraw b k ω l).1)
          (fun l : Fin b ↦ (batchDraw b k ω l).2) r i) := by
    funext ω
    rw [stepSortedLoad_mul_add_le hn b policy k hr ω, phiPotential_batchSortedUpdate,
      phiPotential_apply]
    exact Finset.sum_congr rfl fun i _ ↦ congrArg Real.exp (by ring)
  rw [heq]
  refine (condExp_partialBatch_sum_exp_le hn hμ hpol k hC2 hr hγ0 hγ_lt (Or.inl rfl)).mono
    fun ω hω ↦ hω.trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [phiBin_apply, one_mul, one_mul]

/-- Conditional expectation bound for `Ψ(γ)(stepSortedLoad ... (k * b + r))` given
`allocFiltration (k * b)` for `r ≤ b` (used in Section 4.1, `lem:gamma_continuous`). -/
theorem condExp_partialBatch_psiPotential_le {n b : ℕ} (hn : 0 < n) {μ : Measure ℝ}
    {ζ S C γ : ℝ} (hμ : IsFiniteMgfDist μ ζ S) {policy : ℕ → AllocTraj → Fin n → ℝ}
    (hpol : IsAdaptiveBatchPolicy b policy) (k : ℕ) (hC2 : ∀ ω, SatisfiesC2 (policy k ω) C)
    {r : ℕ} (hr : r ≤ b) (hγ0 : 0 < γ) (hγ_lt : γ < min (ζ / 2) 1) :
    (allocMeasure μ)[fun ω ↦ psiPotential γ (stepSortedLoad hn b policy (k * b + r) ω) |
      allocFiltration (k * b)] ≤ᵐ[allocMeasure μ]
      fun ω ↦ ∑ i : Fin n,
        psiBin γ (batchSortedLoad hn b policy k ω) i *
          (1 + (1 / (n : ℝ) - policy k ω i) * γ + (2 * C / (n : ℝ)) * S * γ ^ 2) ^ r := by
  have heq : (fun ω ↦ psiPotential γ (stepSortedLoad hn b policy (k * b + r) ω)) =
      fun ω ↦ ∑ i : Fin n,
        Real.exp (-1 * γ * batchRawUpdate (batchSortedLoad hn b policy k ω)
          (fun l : Fin b ↦ sampleBin hn (policy k ω) (batchDraw b k ω l).1)
          (fun l : Fin b ↦ (batchDraw b k ω l).2) r i) := by
    funext ω
    rw [stepSortedLoad_mul_add_le hn b policy k hr ω, psiPotential_batchSortedUpdate,
      psiPotential_apply]
    exact Finset.sum_congr rfl fun i _ ↦ congrArg Real.exp (by ring)
  rw [heq]
  refine (condExp_partialBatch_sum_exp_le hn hμ hpol k hC2 hr hγ0 hγ_lt (Or.inr rfl)).mono
    fun ω hω ↦ hω.trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [psiBin_apply]; congr 1 <;> [congr 1; congr 1] <;> ring

/-- Full-batch conditional expectation bound for `Φ(γ)(batchSortedLoad ... (k + 1))` given
`allocFiltration (k * b)` under Condition `C₂` (Section 3, equation (9)). -/
theorem condExp_batch_phiPotential_le {n b : ℕ} (hn : 0 < n) {μ : Measure ℝ}
    {ζ S C γ : ℝ} (hμ : IsFiniteMgfDist μ ζ S) {policy : ℕ → AllocTraj → Fin n → ℝ}
    (hpol : IsAdaptiveBatchPolicy b policy) (k : ℕ) (hC2 : ∀ ω, SatisfiesC2 (policy k ω) C)
    (hγ0 : 0 < γ) (hγ_lt : γ < min (ζ / 2) 1) :
    (allocMeasure μ)[fun ω ↦ phiPotential γ (batchSortedLoad hn b policy (k + 1) ω) |
      allocFiltration (k * b)] ≤ᵐ[allocMeasure μ]
      fun ω ↦ ∑ i : Fin n,
        phiBin γ (batchSortedLoad hn b policy k ω) i *
          (1 + (policy k ω i - 1 / (n : ℝ)) * γ + (2 * C / (n : ℝ)) * S * γ ^ 2) ^ b := by
  rw [show (fun ω ↦ phiPotential γ (batchSortedLoad hn b policy (k + 1) ω)) =
      fun ω ↦ phiPotential γ (stepSortedLoad hn b policy (k * b + b) ω) from funext fun ω ↦ by
    rw [stepSortedLoad_mul_add_le hn b policy k le_rfl ω, batchSortedLoad_succ]]
  exact condExp_partialBatch_phiPotential_le hn hμ hpol k hC2 le_rfl hγ0 hγ_lt

/-- Full-batch conditional expectation bound for `Ψ(γ)(batchSortedLoad ... (k + 1))` given
`allocFiltration (k * b)` under Condition `C₂` (Section 3, equation (13)). -/
theorem condExp_batch_psiPotential_le {n b : ℕ} (hn : 0 < n) {μ : Measure ℝ}
    {ζ S C γ : ℝ} (hμ : IsFiniteMgfDist μ ζ S) {policy : ℕ → AllocTraj → Fin n → ℝ}
    (hpol : IsAdaptiveBatchPolicy b policy) (k : ℕ) (hC2 : ∀ ω, SatisfiesC2 (policy k ω) C)
    (hγ0 : 0 < γ) (hγ_lt : γ < min (ζ / 2) 1) :
    (allocMeasure μ)[fun ω ↦ psiPotential γ (batchSortedLoad hn b policy (k + 1) ω) |
      allocFiltration (k * b)] ≤ᵐ[allocMeasure μ]
      fun ω ↦ ∑ i : Fin n,
        psiBin γ (batchSortedLoad hn b policy k ω) i *
          (1 + (1 / (n : ℝ) - policy k ω i) * γ + (2 * C / (n : ℝ)) * S * γ ^ 2) ^ b := by
  rw [show (fun ω ↦ psiPotential γ (batchSortedLoad hn b policy (k + 1) ω)) =
      fun ω ↦ psiPotential γ (stepSortedLoad hn b policy (k * b + b) ω) from funext fun ω ↦ by
    rw [stepSortedLoad_mul_add_le hn b policy k le_rfl ω, batchSortedLoad_succ]]
  exact condExp_partialBatch_psiPotential_le hn hμ hpol k hC2 le_rfl hγ0 hγ_lt

/-! ### 3. Lemma 3.4 and General-`K` Weak Drift Bound -/

private lemma gamma_lt_min_half_zeta_one_of_le_inv_four_S {μ : Measure ℝ} {ζ S γ : ℝ}
    (hμ : IsFiniteMgfDist μ ζ S) (hγ_le : γ ≤ 1 / (4 * S)) :
    γ < min (ζ / 2) 1 := by
  have hζ_pos : 0 < ζ := hμ.1.2.1
  have hS1 : 1 ≤ S := (le_max_left 1 (1 / ζ)).trans hμ.2.1
  have hS_inv : 1 / ζ ≤ S := (le_max_right 1 (1 / ζ)).trans hμ.2.1
  have hS_pos : 0 < S := by linarith
  have h1 : 1 / S ≤ ζ := by
    rw [div_le_iff₀ hζ_pos, mul_comm] at hS_inv; exact (div_le_iff₀ hS_pos).mpr hS_inv
  have h4_1 : 1 / (4 * S) ≤ 1 / 4 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  have h4_ζ : 1 / (4 * S) ≤ ζ / 4 := by
    rw [show 1 / (4 * S) = (1 / S) / 4 by ring]; linarith
  exact lt_min (by linarith) (by linarith)

private lemma gamma_lt_min_half_zeta_one_of_le_nb {n b : ℕ} (hn : 0 < n) {μ : Measure ℝ}
    {ζ S C γ : ℝ} (hμ : IsFiniteMgfDist μ ζ S) (hC : 1 < C)
    (hb_ge : 2 * C * S / (C - 1) ^ 2 * (n : ℝ) ≤ (b : ℝ))
    (hγ_le : γ ≤ (n : ℝ) / (2 * (C - 1) * (b : ℝ))) :
    γ ≤ (C - 1) / (4 * C * S) ∧ γ < min (ζ / 2) 1 := by
  have hS1 : 1 ≤ S := (le_max_left 1 (1 / ζ)).trans hμ.2.1
  have hS_pos : 0 < S := by linarith
  have hC1_pos : 0 < C - 1 := sub_pos.mpr hC
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hb_pos : (0 : ℝ) < (b : ℝ) := by
    have : 0 < 2 * C * S / (C - 1) ^ 2 * (n : ℝ) := by positivity
    linarith
  have hγ_CS : γ ≤ (C - 1) / (4 * C * S) := by
    refine hγ_le.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hmul := mul_le_mul_of_nonneg_left hb_ge (by positivity : 0 ≤ 2 * (C - 1) ^ 2)
    have hid : 2 * (C - 1) ^ 2 * (2 * C * S / (C - 1) ^ 2 * (n : ℝ)) =
        (n : ℝ) * (4 * C * S) := by field_simp [hC1_pos.ne']; norm_num
    nlinarith [hmul, hid]
  have hγ_4S : γ ≤ 1 / (4 * S) := hγ_CS.trans (by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith)
  exact ⟨hγ_CS, gamma_lt_min_half_zeta_one_of_le_inv_four_S hμ hγ_4S⟩

private lemma one_add_pow_le_quad {b : ℕ} (hb : 1 ≤ b) {a d K_term : ℝ}
    (h_abs : |a + d| * (b : ℝ) ≤ 1)
    (h_quad : d * (b : ℝ) + ((a + d) * (b : ℝ)) ^ 2 ≤ K_term) :
    (1 + (a + d)) ^ b ≤ 1 + a * (b : ℝ) + K_term := by
  have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hub1 : |(a + d) * (b : ℝ)| ≤ 1 := by
    rwa [abs_mul, abs_of_pos (by positivity : 0 < (b : ℝ))]
  have hu1 : |a + d| ≤ 1 := by nlinarith [abs_nonneg (a + d)]
  have h0 : 0 ≤ 1 + (a + d) := by linarith [(abs_le.mp hu1).1]
  have h1 : (1 + (a + d)) ^ b ≤ (Real.exp (a + d)) ^ b :=
    pow_le_pow_left₀ h0 (by linarith [Real.add_one_le_exp (a + d)]) b
  have hexp : (Real.exp (a + d)) ^ b = Real.exp ((a + d) * (b : ℝ)) := by
    rw [← Real.exp_nat_mul]; ring_nf
  have h2 := exp_le_one_add_add_sq_of_le_one (abs_le.mp hub1).2
  linarith [h1, hexp, h2, h_quad]

private lemma condExp_batch_potential_quad_le {n b : ℕ} (hn : 0 < n) (hb : 1 ≤ b)
    {μ : Measure ℝ} {ζ S C γ K : ℝ} (hμ : IsFiniteMgfDist μ ζ S)
    {policy : ℕ → AllocTraj → Fin n → ℝ} (hpol : IsAdaptiveBatchPolicy b policy)
    (k : ℕ) (hC2 : ∀ ω, SatisfiesC2 (policy k ω) C)
    (hγ0 : 0 < γ) (hγ_lt : γ < min (ζ / 2) 1)
    (habs_phi : ∀ ω i,
      |(policy k ω i - 1 / (n : ℝ)) * γ + (2 * C / (n : ℝ)) * S * γ ^ 2| * (b : ℝ) ≤ 1)
    (habs_psi : ∀ ω i,
      |(1 / (n : ℝ) - policy k ω i) * γ + (2 * C / (n : ℝ)) * S * γ ^ 2| * (b : ℝ) ≤ 1)
    (hquad_phi : ∀ ω i,
      (2 * C / (n : ℝ)) * S * γ ^ 2 * (b : ℝ) +
        (((policy k ω i - 1 / (n : ℝ)) * γ +
          (2 * C / (n : ℝ)) * S * γ ^ 2) * (b : ℝ)) ^ 2 ≤
        K * (b : ℝ) * (γ ^ 2 / (n : ℝ)))
    (hquad_psi : ∀ ω i,
      (2 * C / (n : ℝ)) * S * γ ^ 2 * (b : ℝ) +
        (((1 / (n : ℝ) - policy k ω i) * γ +
          (2 * C / (n : ℝ)) * S * γ ^ 2) * (b : ℝ)) ^ 2 ≤
        K * (b : ℝ) * (γ ^ 2 / (n : ℝ))) :
    ((allocMeasure μ)[fun ω ↦ phiPotential γ (batchSortedLoad hn b policy (k + 1) ω) |
        allocFiltration (k * b)] ≤ᵐ[allocMeasure μ]
      fun ω ↦ ∑ i : Fin n, phiBin γ (batchSortedLoad hn b policy k ω) i *
        (1 + (policy k ω i - 1 / (n : ℝ)) * (b : ℝ) * γ +
          K * (b : ℝ) * (γ ^ 2 / (n : ℝ)))) ∧
    ((allocMeasure μ)[fun ω ↦ psiPotential γ (batchSortedLoad hn b policy (k + 1) ω) |
        allocFiltration (k * b)] ≤ᵐ[allocMeasure μ]
      fun ω ↦ ∑ i : Fin n, psiBin γ (batchSortedLoad hn b policy k ω) i *
        (1 + (1 / (n : ℝ) - policy k ω i) * (b : ℝ) * γ +
          K * (b : ℝ) * (γ ^ 2 / (n : ℝ)))) := by
  refine ⟨?_, ?_⟩
  · filter_upwards [condExp_batch_phiPotential_le hn hμ hpol k hC2 hγ0 hγ_lt] with ω hω
    refine hω.trans (Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_left ?_ (phiBin_nonneg _ _ _))
    rw [add_assoc (1 : ℝ)]
    exact (one_add_pow_le_quad hb (habs_phi ω i) (hquad_phi ω i)).trans_eq (by ring)
  · filter_upwards [condExp_batch_psiPotential_le hn hμ hpol k hC2 hγ0 hγ_lt] with ω hω
    refine hω.trans (Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_left ?_ (psiBin_nonneg _ _ _))
    rw [add_assoc (1 : ℝ)]
    exact (one_add_pow_le_quad hb (habs_psi ω i) (hquad_psi ω i)).trans_eq (by ring)

private lemma abs_shift_add_quad_le {A C S γ b n s : ℝ}
    (hC_nn : 0 ≤ C) (hS_nn : 0 ≤ S) (hn_pos : 0 < n) (hb_nn : 0 ≤ b) (hγ0 : 0 < γ)
    (hs : |s| ≤ A / n) (hCSγ : 2 * C * S * γ ≤ A) :
    |s * γ + (2 * C / n) * S * γ ^ 2| * b ≤ 2 * A * b * (γ / n) := by
  have h2 : |s * γ| ≤ (A / n) * γ := by
    rw [abs_mul, abs_of_pos hγ0]; exact mul_le_mul_of_nonneg_right hs hγ0.le
  have h3 : |(2 * C / n) * S * γ ^ 2| = (2 * C * S * γ) * (γ / n) := by
    rw [abs_of_nonneg (by positivity)]; ring
  have h4 : (2 * C * S * γ) * (γ / n) ≤ A * (γ / n) :=
    mul_le_mul_of_nonneg_right hCSγ (by positivity)
  have h5 : |s * γ + (2 * C / n) * S * γ ^ 2| ≤ 2 * A * (γ / n) := by
    linarith [abs_add_le (s * γ) ((2 * C / n) * S * γ ^ 2), h2, h3, h4,
      show (A / n) * γ = A * (γ / n) by ring]
  exact (mul_le_mul_of_nonneg_right h5 hb_nn).trans_eq (by ring)

/-- **Lemma 3.4 (`\label{lem:herd_batching_pot_changes}`, lines 481–576)**:
for any adaptive batch allocation policy satisfying Condition `C₃` with `C > 1`, `Finite-MGF(ζ, S)`
ball weights, batch size `b ≥ 2 * C * S / (C - 1)^2 * n`, and `0 < γ ≤ n / (2 * (C - 1) * b)`,
both `Φ(γ)` and `Ψ(γ)` satisfy the conditional potential bounds required by Theorem 3.3 with
`K = 5 * (C - 1)^2 * b / n` and `R = b`. -/
theorem lem_herd_batching_pot_changes {n b : ℕ} (hn : 0 < n) {μ : Measure ℝ} {ζ S C γ : ℝ}
    (hμ : IsFiniteMgfDist μ ζ S) (hC : 1 < C)
    (hb_ge : 2 * C * S / (C - 1) ^ 2 * (n : ℝ) ≤ (b : ℝ))
    (hγ0 : 0 < γ) (hγ_le : γ ≤ (n : ℝ) / (2 * (C - 1) * (b : ℝ)))
    {policy : ℕ → AllocTraj → Fin n → ℝ} (hpol : IsAdaptiveBatchPolicy b policy)
    (hC3 : ∀ k ω, SatisfiesC3 (policy k ω) C) (k : ℕ) :
    ((allocMeasure μ)[fun ω ↦ phiPotential γ (batchSortedLoad hn b policy (k + 1) ω) |
        allocFiltration (k * b)] ≤ᵐ[allocMeasure μ]
      fun ω ↦ ∑ i : Fin n, phiBin γ (batchSortedLoad hn b policy k ω) i *
        (1 + (policy k ω i - 1 / (n : ℝ)) * (b : ℝ) * γ +
          (5 * (C - 1) ^ 2 * (b : ℝ) / (n : ℝ)) * (b : ℝ) * (γ ^ 2 / (n : ℝ)))) ∧
    ((allocMeasure μ)[fun ω ↦ psiPotential γ (batchSortedLoad hn b policy (k + 1) ω) |
        allocFiltration (k * b)] ≤ᵐ[allocMeasure μ]
      fun ω ↦ ∑ i : Fin n, psiBin γ (batchSortedLoad hn b policy k ω) i *
        (1 + (1 / (n : ℝ) - policy k ω i) * (b : ℝ) * γ +
          (5 * (C - 1) ^ 2 * (b : ℝ) / (n : ℝ)) * (b : ℝ) * (γ ^ 2 / (n : ℝ)))) := by
  have hS1 : 1 ≤ S := (le_max_left 1 (1 / ζ)).trans hμ.2.1
  have hS_pos : 0 < S := by linarith
  have hC1_pos : 0 < C - 1 := sub_pos.mpr hC
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hb_real_pos : (0 : ℝ) < (b : ℝ) := by
    have : 0 < 2 * C * S / (C - 1) ^ 2 * (n : ℝ) := by positivity
    linarith
  have hb1 : 1 ≤ b := Nat.pos_of_ne_zero fun hb0 ↦ by
    rw [hb0, Nat.cast_zero] at hb_real_pos; exact lt_irrefl 0 hb_real_pos
  rcases gamma_lt_min_half_zeta_one_of_le_nb hn hμ hC hb_ge hγ_le with ⟨hγ_CS, hγ_lt⟩
  have h2CSγ : 2 * C * S * γ ≤ C - 1 := by
    have := (le_div_iff₀ (by positivity : 0 < 4 * C * S)).mp hγ_CS; nlinarith
  have h2CS_le : 2 * C * S ≤ (C - 1) ^ 2 * ((b : ℝ) / (n : ℝ)) := by
    have h2 := mul_le_mul_of_nonneg_left ((le_div_iff₀ hn_pos).mpr hb_ge) (sq_nonneg (C - 1))
    have h3 : (C - 1) ^ 2 * (2 * C * S / (C - 1) ^ 2) = 2 * C * S := by field_simp [hC1_pos.ne']
    linarith
  have habs_gen : ∀ (s : ℝ), |s| ≤ (C - 1) / (n : ℝ) →
      |s * γ + (2 * C / (n : ℝ)) * S * γ ^ 2| * (b : ℝ) ≤
        2 * (C - 1) * (b : ℝ) * (γ / (n : ℝ)) := fun s hs ↦
    abs_shift_add_quad_le (by linarith) hS_pos.le hn_pos hb_real_pos.le hγ0 hs h2CSγ
  have h2bγ_le1 : 2 * (C - 1) * (b : ℝ) * (γ / (n : ℝ)) ≤ 1 := by
    have h := (le_div_iff₀ (by positivity : 0 < 2 * (C - 1) * (b : ℝ))).mp hγ_le
    rw [mul_div_assoc', div_le_one hn_pos]; linarith
  have hquad_gen : ∀ (s : ℝ), |s| ≤ (C - 1) / (n : ℝ) →
      (2 * C / (n : ℝ)) * S * γ ^ 2 * (b : ℝ) +
        ((s * γ + (2 * C / (n : ℝ)) * S * γ ^ 2) * (b : ℝ)) ^ 2 ≤
        (5 * (C - 1) ^ 2 * (b : ℝ) / (n : ℝ)) * (b : ℝ) * (γ ^ 2 / (n : ℝ)) := fun s hs ↦ by
    have hsq : ((s * γ + (2 * C / (n : ℝ)) * S * γ ^ 2) * (b : ℝ)) ^ 2 ≤
        (2 * (C - 1) * (b : ℝ) * (γ / (n : ℝ))) ^ 2 := by
      rw [← sq_abs, abs_mul, abs_of_pos hb_real_pos]
      exact pow_le_pow_left₀ (by positivity) (habs_gen s hs) 2
    have hterm1 : (2 * C / (n : ℝ)) * S * γ ^ 2 * (b : ℝ) ≤
        ((C - 1) ^ 2 * ((b : ℝ) / (n : ℝ))) * ((b : ℝ) * (γ ^ 2 / (n : ℝ))) := by
      have hmul := mul_le_mul_of_nonneg_right h2CS_le
        (by positivity : 0 ≤ (b : ℝ) * (γ ^ 2 / (n : ℝ)))
      linarith [hmul, show (2 * C / (n : ℝ)) * S * γ ^ 2 * (b : ℝ) =
        (2 * C * S) * ((b : ℝ) * (γ ^ 2 / (n : ℝ))) by ring]
    have halg :
        ((C - 1) ^ 2 * ((b : ℝ) / (n : ℝ))) * ((b : ℝ) * (γ ^ 2 / (n : ℝ))) +
          (2 * (C - 1) * (b : ℝ) * (γ / (n : ℝ))) ^ 2 =
          (5 * (C - 1) ^ 2 * (b : ℝ) / (n : ℝ)) * (b : ℝ) * (γ ^ 2 / (n : ℝ)) := by ring
    linarith [hterm1, hsq, halg]
  refine condExp_batch_potential_quad_le hn hb1 hμ hpol k (fun ω ↦ (hC3 k ω).satisfiesC2)
    hγ0 hγ_lt (fun ω i ↦ (habs_gen _ (hC3 k ω |>.2 i)).trans h2bγ_le1)
    (fun ω i ↦ (habs_gen _ (by rw [abs_sub_comm]; exact (hC3 k ω).2 i)).trans h2bγ_le1)
    (fun ω i ↦ hquad_gen _ (hC3 k ω |>.2 i))
    (fun ω i ↦ hquad_gen _ (by rw [abs_sub_comm]; exact (hC3 k ω).2 i))

/-- General-`K` weak drift uniform expectation bound valid for all `n ≥ 1` and `b ≥ 1` without
requiring `b ≥ 2 * C * S / (C - 1)^2 * n` (used in Section 4.2 for bounded `n`). -/
theorem weak_drift_expectation_general {n b : ℕ} (hn : 0 < n) (hb : 1 ≤ b)
    {μ : Measure ℝ} {ζ S C δ ε γ : ℝ} (hμ : IsFiniteMgfDist μ ζ S)
    {policy : ℕ → AllocTraj → Fin n → ℝ} (hpol : IsAdaptiveBatchPolicy b policy)
    (hC1 : ∀ k ω, SatisfiesC1 (policy k ω) δ ε)
    (hC2 : ∀ k ω, SatisfiesC2 (policy k ω) C)
    (hγ0 : 0 < γ)
    (hγ_le : γ ≤ min (ε * δ / (8 * (2 * C * S + 4 * C ^ 2 * ((b : ℝ) / (n : ℝ)))))
      (min ((n : ℝ) / (2 * C * (b : ℝ))) (1 / (4 * S)))) :
    ∀ k : ℕ, (∫ ω, gammaPotential γ (batchSortedLoad hn b policy k ω) ∂allocMeasure μ) ≤
      (8 * hyperbolic_cosine_drift_const δ / δ) * (n : ℝ) := by
  have : IsProbabilityMeasure μ := hμ.1.1
  set K_gen : ℝ := 2 * C * S + 4 * C ^ 2 * ((b : ℝ) / (n : ℝ))
  have hC1_pos : 1 < C := (hC2 0 (fun _ ↦ (0, 0))).1
  have hC_pos : 0 < C := by linarith
  have hS1 : 1 ≤ S := (le_max_left 1 (1 / ζ)).trans hμ.2.1
  have hS_pos : 0 < S := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
  have hK_pos : 0 < K_gen := by positivity
  have hγ_K : γ ≤ ε * δ / (8 * K_gen) := hγ_le.trans (min_le_left _ _)
  have hγ_nb : γ ≤ (n : ℝ) / (2 * C * (b : ℝ)) :=
    hγ_le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hγ_4S : γ ≤ 1 / (4 * S) :=
    hγ_le.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hγ_lt : γ < min (ζ / 2) 1 := gamma_lt_min_half_zeta_one_of_le_inv_four_S hμ hγ_4S
  have hγ_hi : γ ≤ min 1 (ε * δ / (8 * K_gen)) :=
    le_min (hγ_lt.le.trans (min_le_right _ _)) hγ_K
  have h2CSγ : 2 * C * S * γ ≤ C := by
    have := (le_div_iff₀ (by positivity : 0 < 4 * S)).mp hγ_4S; nlinarith [hC_pos]
  have h2Cbγ : 2 * C * (b : ℝ) * (γ / (n : ℝ)) ≤ 1 := by
    have := (le_div_iff₀ (by positivity : 0 < 2 * C * (b : ℝ))).mp hγ_nb
    rw [mul_div_assoc', div_le_one hn_pos]; linarith
  have habs_s : ∀ (k : ℕ) (ω : AllocTraj) (i : Fin n),
      |policy k ω i - 1 / (n : ℝ)| ≤ C / (n : ℝ) := fun k ω i ↦ by
    have hp0 : 0 ≤ policy k ω i := (hpol.2 k ω).nonneg i
    have hpC : policy k ω i ≤ C / (n : ℝ) := (hC2 k ω).2 i
    have h1n_nn : 0 ≤ 1 / (n : ℝ) := by positivity
    have h1n_le : 1 / (n : ℝ) ≤ C / (n : ℝ) := div_le_div_of_nonneg_right hC1_pos.le hn_pos.le
    rw [abs_le]; constructor <;> linarith
  have habs_gen : ∀ (s : ℝ), |s| ≤ C / (n : ℝ) →
      |s * γ + (2 * C / (n : ℝ)) * S * γ ^ 2| * (b : ℝ) ≤
        2 * C * (b : ℝ) * (γ / (n : ℝ)) := fun s hs ↦
    abs_shift_add_quad_le hC_pos.le hS_pos.le hn_pos hb_pos.le hγ0 hs h2CSγ
  have hquad_gen : ∀ (s : ℝ), |s| ≤ C / (n : ℝ) →
      (2 * C / (n : ℝ)) * S * γ ^ 2 * (b : ℝ) +
        ((s * γ + (2 * C / (n : ℝ)) * S * γ ^ 2) * (b : ℝ)) ^ 2 ≤
        K_gen * (b : ℝ) * (γ ^ 2 / (n : ℝ)) := fun s hs ↦ by
    have hsq : ((s * γ + (2 * C / (n : ℝ)) * S * γ ^ 2) * (b : ℝ)) ^ 2 ≤
        (2 * C * (b : ℝ) * (γ / (n : ℝ))) ^ 2 := by
      rw [← sq_abs, abs_mul, abs_of_pos hb_pos]
      exact pow_le_pow_left₀ (by positivity) (habs_gen s hs) 2
    linarith [hsq, show (2 * C / (n : ℝ)) * S * γ ^ 2 * (b : ℝ) +
      (2 * C * (b : ℝ) * (γ / (n : ℝ))) ^ 2 = K_gen * (b : ℝ) * (γ ^ 2 / (n : ℝ)) by
        dsimp only [K_gen]; ring]
  have hpot := fun k ↦ condExp_batch_potential_quad_le hn hb hμ hpol k (hC2 k) hγ0 hγ_lt
    (fun ω i ↦ (habs_gen _ (habs_s k ω i)).trans h2Cbγ)
    (fun ω i ↦ (habs_gen _ (by rw [abs_sub_comm]; exact habs_s k ω i)).trans h2Cbγ)
    (fun ω i ↦ hquad_gen _ (habs_s k ω i))
    (fun ω i ↦ hquad_gen _ (by rw [abs_sub_comm]; exact habs_s k ω i))
  exact (hyperbolic_cosine_expectation_of_condExp_potential (allocMeasure μ)
    (fun t ↦ allocFiltration (t * b)) (fun t ↦ allocFiltration.le (t * b))
    hn hK_pos hγ0 hγ_hi hb_pos
    (measurable_batchSortedLoad hn b hpol.1)
    (fun k ω ↦ isSortedNormalized_batchSortedLoad hn b policy k ω)
    (batchSortedLoad_zero hn b policy) (fun k ω ↦ hpol.2 k ω) hC1
    (integrable_gammaPotential_batchSortedLoad_of_isFiniteMgfDist hn hμ hpol hγ0 hγ_lt)
    (fun k ↦ (hpot k).1) (fun k ↦ (hpot k).2)).2

/-! ### 4. Theorem 3.1, Corollary 3.2, and Remark 3.5 -/

private lemma satisfiesC1_satisfiesC3_eps_mul_delta_le {n : ℕ} (hn2 : 2 ≤ n)
    {p : Fin n → ℝ} {δ ε C : ℝ} (hC1 : SatisfiesC1 p δ ε) (hC3 : SatisfiesC3 p C) :
    ε * δ ≤ C - 1 := by
  rcases (satisfiesC1_iff p δ ε).mp hC1 with ⟨hδ0, hδ1, hε0, _hε1, hlo, hhi⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  rcases le_or_gt (1 : ℝ) (δ * (n : ℝ)) with hdn | hdn
  · have h1 := hlo 1 le_rfl (by simpa only [Nat.cast_one] using hdn)
    have hfil : Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) + 1 ≤ 1) = {⟨0, by omega⟩} := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Fin.ext_iff]; omega
    rw [hfil, Finset.sum_singleton, Nat.cast_one] at h1
    have hC3_0 := (abs_le.mp (hC3.2 ⟨0, by omega⟩)).1
    have hle : ε / (n : ℝ) ≤ (C - 1) / (n : ℝ) := by
      linarith [show (1 - ε) * (1 / (n : ℝ)) = 1 / (n : ℝ) - ε / (n : ℝ) by ring]
    have hεC : ε ≤ C - 1 := (div_le_div_iff_of_pos_right hn_pos).mp hle
    nlinarith
  · have h2n : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    have h2 := hhi n (by linarith) le_rfl
    have hfil : Finset.univ.filter (fun i : Fin n ↦ n ≤ (i : ℕ) + 1) =
        {⟨n - 1, by omega⟩} := by
      ext i; have hi := i.isLt
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
      omega
    rw [hfil, Finset.sum_singleton] at h2
    have hC3_n := (abs_le.mp (hC3.2 ⟨n - 1, by omega⟩)).2
    have h1δ_pos : 0 < 1 - δ := sub_pos.mpr hδ1
    rw [show (1 + ε * (δ / (1 - δ))) * (((n : ℝ) - (n : ℝ) + 1) / (n : ℝ)) =
      1 / (n : ℝ) + (ε * δ / (1 - δ)) / (n : ℝ) by ring] at h2
    have hdiv : ε * δ / (1 - δ) ≤ C - 1 :=
      (div_le_div_iff_of_pos_right hn_pos).mp (by linarith)
    exact ((le_div_iff₀ h1δ_pos).mpr (by nlinarith [mul_pos hε0 hδ0])).trans hdiv

private def weakGapConst (δ : ℝ) : ℝ :=
  40 * (Real.log (8 * hyperbolic_cosine_drift_const δ / δ) / Real.log 2 + 3) / δ

private lemma weakGapConst_pos {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    0 < weakGapConst δ := by
  have hc_ge : 16 < hyperbolic_cosine_drift_const δ := by
    rw [hyperbolic_cosine_drift_const_apply, lt_div_iff₀ (sub_pos.mpr hδ1)]; linarith
  have hlog : 0 < Real.log (8 * hyperbolic_cosine_drift_const δ / δ) :=
    Real.log_pos (by rw [lt_div_iff₀ hδ0]; linarith)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  dsimp only [weakGapConst]; positivity

private lemma weak_gap_prob_of_expectation_gammaPotential_le {n b : ℕ} (hn : 0 < n) (hb : 0 < b)
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {policy : ℕ → AllocTraj → Fin n → ℝ}
    (hpol_meas : ∀ j : ℕ, Measurable[allocFiltration (j * b)] (policy j))
    {δ ε C γ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hε0 : 0 < ε) (hC : 1 < C)
    (hγ0 : 0 < γ) (hγ_eq : γ = ε * δ / (40 * (C - 1) ^ 2 * ((b : ℝ) / (n : ℝ))))
    {m : ℕ} (hm : b ∣ m)
    (hf_int : Integrable (fun ω ↦ gammaPotential γ (batchSortedLoad hn b policy (m / b) ω))
      (allocMeasure μ))
    (hexp : (∫ ω, gammaPotential γ (batchSortedLoad hn b policy (m / b) ω) ∂allocMeasure μ) ≤
      (8 * hyperbolic_cosine_drift_const δ / δ) * (n : ℝ)) :
    1 - (n : ℝ) ^ (-2 : ℝ) ≤
      (allocMeasure μ).real
        {ω : AllocTraj |
          ∀ i : Fin n,
            |stepSortedLoad hn b policy m ω i| ≤
              weakGapConst δ * ((C - 1) ^ 2 / ε) * ((b : ℝ) / (n : ℝ)) * Real.log (n : ℝ)} := by
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn) with rfl | hn2
  · rw [Nat.cast_one, show (1 : ℝ) - (1 : ℝ) ^ (-2 : ℝ) = 0 by norm_num]
    exact measureReal_nonneg
  · let j : ℕ := m / b
    have hstep_eq : ∀ ω, stepSortedLoad hn b policy m ω = batchSortedLoad hn b policy j ω :=
      fun ω ↦ by rw [← Nat.div_mul_cancel hm]; exact stepSortedLoad_mul_right hn hb policy j ω
    let c : ℝ := hyperbolic_cosine_drift_const δ
    have hc_pos : 0 < c := hyperbolic_cosine_drift_const_pos hδ1
    have hc_ge : 16 < c := by
      dsimp only [c]; rw [hyperbolic_cosine_drift_const_apply, lt_div_iff₀ (sub_pos.mpr hδ1)]
      linarith
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    let T : ℝ := (8 * c / δ) * (n : ℝ) ^ 3
    have hT_pos : 0 < T := by positivity
    let f : AllocTraj → ℝ := fun ω ↦ gammaPotential γ (batchSortedLoad hn b policy j ω)
    have hf_meas : Measurable f := (measurable_gammaPotential γ).comp
      ((measurable_batchSortedLoad hn b hpol_meas j).mono (allocFiltration.le _) le_rfl)
    have hmarkov := mul_meas_ge_le_integral_of_nonneg
      (Filter.Eventually.of_forall fun ω ↦ gammaPotential_nonneg γ _) hf_int T
    have hT_eq : T * (n : ℝ) ^ (-2 : ℝ) = (8 * c / δ) * (n : ℝ) := by
      rw [Real.rpow_neg hn_pos.le, show ((n : ℝ) ^ (2 : ℝ)) = (n : ℝ) ^ 2 by norm_cast]
      dsimp only [T]; field_simp [hn_pos.ne']
    have hprob_bad : (allocMeasure μ).real {ω | T ≤ f ω} ≤ (n : ℝ) ^ (-2 : ℝ) :=
      le_of_mul_le_mul_left (hmarkov.trans (hexp.trans_eq hT_eq.symm)) hT_pos
    have hs : MeasurableSet {ω | T ≤ f ω} := hf_meas measurableSet_Ici
    have hcompl : 1 - (n : ℝ) ^ (-2 : ℝ) ≤ (allocMeasure μ).real {ω | T ≤ f ω}ᶜ := by
      rw [probReal_compl_eq_one_sub hs]; linarith
    have hlog_T : Real.log T ≤ (Real.log (8 * c / δ) / Real.log 2 + 3) * Real.log (n : ℝ) := by
      have h1 : Real.log T = Real.log (8 * c / δ) + 3 * Real.log (n : ℝ) := by
        dsimp only [T]; rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]; ring
      have hlog_c_nn : 0 ≤ Real.log (8 * c / δ) :=
        (Real.log_pos (by rw [lt_div_iff₀ hδ0]; linarith)).le
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
      have hlog2_le : Real.log 2 ≤ Real.log (n : ℝ) :=
        Real.log_le_log (by norm_num) (by exact_mod_cast hn2)
      have h2 := mul_le_mul_of_nonneg_left hlog2_le (div_nonneg hlog_c_nn hlog2_pos.le)
      rw [div_mul_cancel₀ _ hlog2_pos.ne'] at h2; linarith
    have hdiv_eq : ((Real.log (8 * c / δ) / Real.log 2 + 3) * Real.log (n : ℝ)) / γ =
        weakGapConst δ * ((C - 1) ^ 2 / ε) * ((b : ℝ) / (n : ℝ)) * Real.log (n : ℝ) := by
      rw [hγ_eq]; dsimp only [weakGapConst, c]
      have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
      field_simp [hδ0.ne', hε0.ne', (sub_pos.mpr hC).ne', hb_pos.ne', hn_pos.ne']
    refine hcompl.trans (measureReal_mono fun ω hω i ↦ ?_)
    rw [hstep_eq ω]
    exact (abs_le_log_div_of_gammaPotential_le hγ0 (le_of_not_ge hω) i).trans
      ((div_le_div_of_nonneg_right hlog_T hγ0.le).trans_eq hdiv_eq)

private lemma weak_gap_gamma_setup {n b : ℕ} (hn2 : 2 ≤ n) {μ : Measure ℝ}
    {ζ S δ ε C : ℝ} (hμ : IsFiniteMgfDist μ ζ S) (hC : 1 < C)
    (hb_ge : 2 * C * S / (C - 1) ^ 2 * (n : ℝ) ≤ (b : ℝ))
    (hε0 : 0 < ε) (hδ0 : 0 < δ) (hεδ : ε * δ ≤ C - 1) :
    let K : ℝ := 5 * (C - 1) ^ 2 * (b : ℝ) / (n : ℝ)
    let γ : ℝ := ε * δ / (40 * (C - 1) ^ 2 * ((b : ℝ) / (n : ℝ)))
    0 < b ∧ 0 < (b : ℝ) ∧ 0 < K ∧ 0 < γ ∧ γ = ε * δ / (8 * K) ∧
      γ ≤ (n : ℝ) / (2 * (C - 1) * (b : ℝ)) ∧
      γ < min (ζ / 2) 1 ∧ γ ≤ min 1 (ε * δ / (8 * K)) := by
  intro K γ
  have hS1 : 1 ≤ S := (le_max_left 1 (1 / ζ)).trans hμ.2.1
  have hC1_pos : 0 < C - 1 := sub_pos.mpr hC
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hb_real_pos : (0 : ℝ) < (b : ℝ) := by
    have : 0 < 2 * C * S / (C - 1) ^ 2 * (n : ℝ) := by positivity
    linarith
  have hb : 0 < b := Nat.pos_of_ne_zero fun hb0 ↦ by
    rw [hb0, Nat.cast_zero] at hb_real_pos; exact lt_irrefl 0 hb_real_pos
  have hK_pos : 0 < K := by positivity
  have hγ0 : 0 < γ := by positivity
  have hγ_K_eq : γ = ε * δ / (8 * K) := by
    dsimp only [γ, K]; field_simp [hC1_pos.ne', hb_real_pos.ne', hn_pos.ne']; ring
  have hγ_le : γ ≤ (n : ℝ) / (2 * (C - 1) * (b : ℝ)) := by
    refine (div_le_div_of_nonneg_right hεδ (by positivity)).trans ?_
    rw [show (C - 1) / (40 * (C - 1) ^ 2 * ((b : ℝ) / (n : ℝ))) =
      (n : ℝ) / (40 * (C - 1) * (b : ℝ)) by
        field_simp [hC1_pos.ne', hb_real_pos.ne', hn_pos.ne']]
    exact div_le_div_of_nonneg_left hn_pos.le (by positivity) (by nlinarith)
  have hγ_lt := (gamma_lt_min_half_zeta_one_of_le_nb (by omega) hμ hC hb_ge hγ_le).2
  exact ⟨hb, hb_real_pos, hK_pos, hγ0, hγ_K_eq, hγ_le, hγ_lt,
    le_min (hγ_lt.le.trans (min_le_right _ _)) hγ_K_eq.le⟩

/-- **Theorem 3.1 (`\label{thm:herd_weak_gap_bound}`, lines 427–433 and 585–602)**:
for any quantile parameter `δ ∈ (0, 1)`, there exists a constant `k = k(δ) > 0` such that for
every `Finite-MGF(ζ, S)` weight distribution `μ`, number of bins `n ≥ 1`, bias `ε ∈ (0, 1)`,
condition constant `C > 1`, batch size `b ≥ 2 * C * S / (C - 1) ^ 2 * n`, adaptive batch
allocation policy satisfying Conditions `C₁(δ, ε)` and `C₃(C)` at every batch, and step `m`
divisible by `b`,
`P[∀ i, |y_i^m| ≤ k * ((C - 1) ^ 2 / ε) * (b / n) * log n] ≥ 1 - n ^ (-2)`. -/
theorem thm_herd_weak_gap_bound {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ k : ℝ, 0 < k ∧
      ∀ {n b : ℕ} (hn : 0 < n) {μ : Measure ℝ} {ζ S ε C : ℝ},
        IsFiniteMgfDist μ ζ S → 1 < C →
        2 * C * S / (C - 1) ^ 2 * (n : ℝ) ≤ (b : ℝ) →
        ∀ {policy : ℕ → AllocTraj → Fin n → ℝ}, IsAdaptiveBatchPolicy b policy →
        (∀ j ω, SatisfiesC1 (policy j ω) δ ε) →
        (∀ j ω, SatisfiesC3 (policy j ω) C) →
        ∀ {m : ℕ}, b ∣ m →
        1 - (n : ℝ) ^ (-2 : ℝ) ≤
          (allocMeasure μ).real
            {ω : AllocTraj |
              ∀ i : Fin n,
                |stepSortedLoad hn b policy m ω i| ≤
                  k * ((C - 1) ^ 2 / ε) * ((b : ℝ) / (n : ℝ)) * Real.log (n : ℝ)} := by
  refine ⟨weakGapConst δ, weakGapConst_pos hδ0 hδ1, ?_⟩
  intro n b hn μ ζ S ε C hμ hC hb_ge policy hpol hC1 hC3 m hm
  have : IsProbabilityMeasure μ := hμ.1.1
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn) with rfl | hn2
  · rw [Nat.cast_one, show (1 : ℝ) - (1 : ℝ) ^ (-2 : ℝ) = 0 by norm_num]
    exact measureReal_nonneg
  · rcases (satisfiesC1_iff (policy 0 (fun _ ↦ (0, 0))) δ ε).mp
        (hC1 0 (fun _ ↦ (0, 0))) with ⟨_, _, hε0, _, _, _⟩
    have hεδ : ε * δ ≤ C - 1 :=
      satisfiesC1_satisfiesC3_eps_mul_delta_le hn2 (hC1 0 (fun _ ↦ (0, 0)))
        (hC3 0 (fun _ ↦ (0, 0)))
    let K : ℝ := 5 * (C - 1) ^ 2 * (b : ℝ) / (n : ℝ)
    let γ : ℝ := ε * δ / (40 * (C - 1) ^ 2 * ((b : ℝ) / (n : ℝ)))
    rcases weak_gap_gamma_setup hn2 hμ hC hb_ge hε0 hδ0 hεδ with
      ⟨hb, hb_real_pos, hK_pos, hγ0, _, hγ_le, hγ_lt, hγ_hi⟩
    have hInt := integrable_gammaPotential_batchSortedLoad_of_isFiniteMgfDist hn hμ hpol hγ0 hγ_lt
    have hexp := (hyperbolic_cosine_expectation_of_condExp_potential (allocMeasure μ)
      (fun t ↦ allocFiltration (t * b)) (fun t ↦ allocFiltration.le (t * b))
      hn hK_pos hγ0 hγ_hi hb_real_pos
      (measurable_batchSortedLoad hn b hpol.1)
      (fun k ω ↦ isSortedNormalized_batchSortedLoad hn b policy k ω)
      (batchSortedLoad_zero hn b policy)
      (fun k ω ↦ hpol.2 k ω) hC1 hInt
      (fun k ↦ (lem_herd_batching_pot_changes hn hμ hC hb_ge hγ0 hγ_le hpol hC3 k).1)
      (fun k ↦ (lem_herd_batching_pot_changes hn hμ hC hb_ge hγ0 hγ_le hpol hC3 k).2)).2
      (m / b)
    exact weak_gap_prob_of_expectation_gammaPotential_le hn hb hpol.1 hδ0 hδ1 hε0 hC
      hγ0 rfl hm (hInt (m / b)) hexp

private lemma tieBroken_sum_linear_eq {n b : ℕ} (hn : 0 < n) (p : Fin n → ℝ) (k : ℕ)
    (ω : AllocTraj) (f : Fin n → ℝ)
    (hf : ∀ i j : Fin n,
      batchSortedLoad hn b (tieBrokenPolicy hn b p) k ω i =
        batchSortedLoad hn b (tieBrokenPolicy hn b p) k ω j → f i = f j)
    {g : ℝ → ℝ} (a c : ℝ) (hg : ∀ x : ℝ, g x = a + c * x) :
    (∑ i : Fin n, f i * g (tieBrokenPolicy hn b p k ω i)) =
      ∑ i : Fin n, f i * g (constBatchPolicy p k ω i) := by
  have hsplit : ∀ q : Fin n → ℝ,
      (∑ i : Fin n, f i * g (q i)) =
        (∑ i : Fin n, f i * a) + c * (∑ i : Fin n, f i * q i) := fun q ↦ by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hg]; ring
  rw [hsplit, hsplit, sum_mul_tieBrokenPolicy_eq hn b p k ω f hf]
  simp only [constBatchPolicy_apply]

/-- **Remark 3.5 (`\label{thm:herd_weak_gap_bound}` with random tie-breaking, lines 581–583)**:
for any quantile parameter `δ ∈ (0, 1)`, there exists a constant `k = k(δ) > 0` such that for
every `Finite-MGF(ζ, S)` weight distribution `μ`, number of bins `n ≥ 1`, base probability vector
`p` satisfying `IsProbVec p`, `SatisfiesC1 p δ ε`, and `SatisfiesC3 p C` (`C > 1`), batch size
`b ≥ 2 * C * S / (C - 1) ^ 2 * n`, and step `m` divisible by `b`, the random tie-breaking
process `tieBrokenPolicy hn b p` satisfies
`P[∀ i, |y_i^m| ≤ k * ((C - 1) ^ 2 / ε) * (b / n) * log n] ≥ 1 - n ^ (-2)`. -/
theorem thm_herd_weak_gap_bound_tieBroken {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ k : ℝ, 0 < k ∧
      ∀ {n b : ℕ} (hn : 0 < n) {μ : Measure ℝ} {ζ S ε C : ℝ},
        IsFiniteMgfDist μ ζ S → ∀ {p : Fin n → ℝ}, IsProbVec p →
        SatisfiesC1 p δ ε → SatisfiesC3 p C →
        2 * C * S / (C - 1) ^ 2 * (n : ℝ) ≤ (b : ℝ) →
        ∀ {m : ℕ}, b ∣ m →
        1 - (n : ℝ) ^ (-2 : ℝ) ≤
          (allocMeasure μ).real
            {ω : AllocTraj |
              ∀ i : Fin n,
                |stepSortedLoad hn b (tieBrokenPolicy hn b p) m ω i| ≤
                  k * ((C - 1) ^ 2 / ε) * ((b : ℝ) / (n : ℝ)) * Real.log (n : ℝ)} := by
  refine ⟨weakGapConst δ, weakGapConst_pos hδ0 hδ1, ?_⟩
  intro n b hn μ ζ S ε C hμ p hp hC1 hC3 hb_ge m hm
  have : IsProbabilityMeasure μ := hμ.1.1
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn) with rfl | hn2
  · rw [Nat.cast_one, show (1 : ℝ) - (1 : ℝ) ^ (-2 : ℝ) = 0 by norm_num]
    exact measureReal_nonneg
  · have hC : 1 < C := hC3.1
    rcases (satisfiesC1_iff p δ ε).mp hC1 with ⟨_, _, hε0, _, _, _⟩
    have hεδ : ε * δ ≤ C - 1 := satisfiesC1_satisfiesC3_eps_mul_delta_le hn2 hC1 hC3
    let K : ℝ := 5 * (C - 1) ^ 2 * (b : ℝ) / (n : ℝ)
    let γ : ℝ := ε * δ / (40 * (C - 1) ^ 2 * ((b : ℝ) / (n : ℝ)))
    rcases weak_gap_gamma_setup hn2 hμ hC hb_ge hε0 hδ0 hεδ with
      ⟨hb, hb_real_pos, hK_pos, hγ0, _, hγ_le, hγ_lt, hγ_hi⟩
    let pol := tieBrokenPolicy hn b p
    have hpol : IsAdaptiveBatchPolicy b pol := isAdaptiveBatchPolicy_tieBrokenPolicy hn b hp
    have hpol_C3 : ∀ j ω, SatisfiesC3 (pol j ω) C :=
      fun j ω ↦ satisfiesC3_tieBrokenPolicy hn b hC3 j ω
    have hInt := integrable_gammaPotential_batchSortedLoad_of_isFiniteMgfDist hn hμ hpol hγ0 hγ_lt
    have hPhi_pot : ∀ k : ℕ,
        (allocMeasure μ)[fun ω ↦ phiPotential γ (batchSortedLoad hn b pol (k + 1) ω) |
          allocFiltration (k * b)] ≤ᵐ[allocMeasure μ]
          fun ω ↦ ∑ i : Fin n, phiBin γ (batchSortedLoad hn b pol k ω) i *
            (1 + (constBatchPolicy p k ω i - 1 / (n : ℝ)) * (b : ℝ) * γ +
              K * (b : ℝ) * (γ ^ 2 / (n : ℝ))) := fun k ↦ by
      refine (lem_herd_batching_pot_changes hn hμ hC hb_ge hγ0 hγ_le hpol hpol_C3 k).1.mono
        fun ω hω ↦ hω.trans_eq (tieBroken_sum_linear_eq hn p k ω
          (phiBin γ (batchSortedLoad hn b pol k ω))
          (fun i j hij ↦ by
            simp only [phiBin_apply]; exact congrArg (fun t ↦ Real.exp (γ * t)) hij)
          (g := fun x ↦ 1 + (x - 1 / (n : ℝ)) * (b : ℝ) * γ + K * (b : ℝ) * (γ ^ 2 / (n : ℝ)))
          (1 - 1 / (n : ℝ) * (b : ℝ) * γ + K * (b : ℝ) * (γ ^ 2 / (n : ℝ))) ((b : ℝ) * γ)
          fun _ ↦ by ring)
    have hPsi_pot : ∀ k : ℕ,
        (allocMeasure μ)[fun ω ↦ psiPotential γ (batchSortedLoad hn b pol (k + 1) ω) |
          allocFiltration (k * b)] ≤ᵐ[allocMeasure μ]
          fun ω ↦ ∑ i : Fin n, psiBin γ (batchSortedLoad hn b pol k ω) i *
            (1 + (1 / (n : ℝ) - constBatchPolicy p k ω i) * (b : ℝ) * γ +
              K * (b : ℝ) * (γ ^ 2 / (n : ℝ))) := fun k ↦ by
      refine (lem_herd_batching_pot_changes hn hμ hC hb_ge hγ0 hγ_le hpol hpol_C3 k).2.mono
        fun ω hω ↦ hω.trans_eq (tieBroken_sum_linear_eq hn p k ω
          (psiBin γ (batchSortedLoad hn b pol k ω))
          (fun i j hij ↦ by
            simp only [psiBin_apply]; exact congrArg (fun t ↦ Real.exp (-γ * t)) hij)
          (g := fun x ↦ 1 + (1 / (n : ℝ) - x) * (b : ℝ) * γ + K * (b : ℝ) * (γ ^ 2 / (n : ℝ)))
          (1 + 1 / (n : ℝ) * (b : ℝ) * γ + K * (b : ℝ) * (γ ^ 2 / (n : ℝ))) (-((b : ℝ) * γ))
          fun _ ↦ by ring)
    have hexp := (hyperbolic_cosine_expectation_of_condExp_potential (allocMeasure μ)
      (fun t ↦ allocFiltration (t * b)) (fun t ↦ allocFiltration.le (t * b))
      hn hK_pos hγ0 hγ_hi hb_real_pos
      (measurable_batchSortedLoad hn b hpol.1)
      (fun k ω ↦ isSortedNormalized_batchSortedLoad hn b pol k ω)
      (batchSortedLoad_zero hn b pol)
      (fun _ _ ↦ hp) (fun _ _ ↦ hC1) hInt hPhi_pot hPsi_pot).2 (m / b)
    exact weak_gap_prob_of_expectation_gammaPotential_le hn hb hpol.1 hδ0 hδ1 hε0 hC
      hγ0 rfl hm (hInt (m / b)) hexp

private lemma onePlusBeta_weak_params {n b : ℕ} (hn : 0 < n) {μ : Measure ℝ} {ζ S : ℝ}
    (hμ : IsFiniteMgfDist μ ζ S) (hS_le : S ≤ (b : ℝ) / (4 * (n : ℝ))) :
    let β : ℝ := Real.sqrt (4 * S * (n : ℝ) / (b : ℝ))
    0 < β ∧ β ≤ 1 ∧ 1 < 1 + β ∧
      IsProbVec (onePlusBetaVec n β) ∧
      SatisfiesC1 (onePlusBetaVec n β) (1 / 4) (β / 2) ∧
      SatisfiesC3 (onePlusBetaVec n β) (1 + β) ∧
      2 * (1 + β) * S / ((1 + β) - 1) ^ 2 * (n : ℝ) ≤ (b : ℝ) ∧
      ∀ k₀ : ℝ,
        k₀ * (((1 + β) - 1) ^ 2 / (β / 2)) * ((b : ℝ) / (n : ℝ)) * Real.log (n : ℝ) =
          (4 * k₀) * Real.sqrt (S * (b : ℝ) / (n : ℝ)) * Real.log (n : ℝ) := by
  intro β
  have hS1 : 1 ≤ S := (le_max_left 1 (1 / ζ)).trans hμ.2.1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h4Sn_le : 4 * S * (n : ℝ) ≤ (b : ℝ) := by
    have := (le_div_iff₀ (by positivity : 0 < 4 * (n : ℝ))).mp hS_le
    linarith
  have hb_pos : (0 : ℝ) < (b : ℝ) := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith
  have hβ_sq_pos : 0 < 4 * S * (n : ℝ) / (b : ℝ) := by positivity
  have hβ0 : 0 < β := Real.sqrt_pos.mpr hβ_sq_pos
  have hβ1 : β ≤ 1 := Real.sqrt_le_one.mpr ((div_le_one hb_pos).mpr h4Sn_le)
  have hβ_sq : β ^ 2 = 4 * S * (n : ℝ) / (b : ℝ) := Real.sq_sqrt hβ_sq_pos.le
  have hb_ge : 2 * (1 + β) * S / ((1 + β) - 1) ^ 2 * (n : ℝ) ≤ (b : ℝ) := by
    rw [add_sub_cancel_left, div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < β ^ 2), hβ_sq]
    have h1 : 2 * (1 + β) * S * (n : ℝ) ≤ 4 * S * (n : ℝ) := by
      have hSn : 0 ≤ S * (n : ℝ) := by positivity
      nlinarith
    have h2 : (b : ℝ) * (4 * S * (n : ℝ) / (b : ℝ)) = 4 * S * (n : ℝ) := by
      field_simp [hb_pos.ne']
    linarith
  have hconst : ∀ k₀ : ℝ,
      k₀ * (((1 + β) - 1) ^ 2 / (β / 2)) * ((b : ℝ) / (n : ℝ)) * Real.log (n : ℝ) =
        (4 * k₀) * Real.sqrt (S * (b : ℝ) / (n : ℝ)) * Real.log (n : ℝ) := by
    intro k₀
    have h1 : ((1 + β) - 1) ^ 2 / (β / 2) = 2 * β := by
      rw [add_sub_cancel_left]; field_simp [hβ0.ne']
    have h2 : β * ((b : ℝ) / (n : ℝ)) = 2 * Real.sqrt (S * (b : ℝ) / (n : ℝ)) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ β * ((b : ℝ) / (n : ℝ))), mul_pow, hβ_sq,
        show (4 * S * (n : ℝ) / (b : ℝ)) * ((b : ℝ) / (n : ℝ)) ^ 2 =
          (2 : ℝ) ^ 2 * (S * (b : ℝ) / (n : ℝ)) by field_simp [hb_pos.ne', hn_pos.ne']; ring,
        Real.sqrt_mul (by norm_num), Real.sqrt_sq (by positivity)]
    rw [h1]
    calc
      k₀ * (2 * β) * ((b : ℝ) / (n : ℝ)) * Real.log (n : ℝ)
        = (2 * k₀) * (β * ((b : ℝ) / (n : ℝ))) * Real.log (n : ℝ) := by ring
      _ = (2 * k₀) * (2 * Real.sqrt (S * (b : ℝ) / (n : ℝ))) * Real.log (n : ℝ) := by rw [h2]
      _ = (4 * k₀) * Real.sqrt (S * (b : ℝ) / (n : ℝ)) * Real.log (n : ℝ) := by ring
  exact ⟨hβ0, hβ1, by linarith, isProbVec_onePlusBetaVec hn hβ0.le hβ1,
    satisfiesC1_onePlusBetaVec hn hβ0 hβ1, satisfiesC3_onePlusBetaVec hn hβ0, hb_ge, hconst⟩

/-- **Corollary 3.2 (`\label{cor:weak_bound}`, lines 438–443)**:
for `b ≥ n * log n`, any `Finite-MGF(ζ, S)` weight distribution with `S ∈ [1, b / (4n)]`, and
the `(1 + β)`-process with `β = √(4 * S * n / b)`, at any step `m` divisible by `b`,
`P[Gap(m) ≤ k * √(S * b / n) * log n] ≥ 1 - n ^ (-2)` for a universal constant `k > 0`. -/
theorem cor_weak_bound :
    ∃ k : ℝ, 0 < k ∧
      ∀ {n b : ℕ} (hn : 0 < n) {μ : Measure ℝ} {ζ S : ℝ},
        IsFiniteMgfDist μ ζ S →
        (n : ℝ) * Real.log (n : ℝ) ≤ (b : ℝ) →
        S ≤ (b : ℝ) / (4 * (n : ℝ)) →
        ∀ {m : ℕ}, b ∣ m →
        let β : ℝ := Real.sqrt (4 * S * (n : ℝ) / (b : ℝ))
        1 - (n : ℝ) ^ (-2 : ℝ) ≤
          (allocMeasure μ).real
            {ω : AllocTraj |
              stepGap hn b (constBatchPolicy (onePlusBetaVec n β)) m ω ≤
                k * Real.sqrt (S * (b : ℝ) / (n : ℝ)) * Real.log (n : ℝ)} := by
  rcases thm_herd_weak_gap_bound (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num) with
    ⟨k₀, hk₀, hbound⟩
  refine ⟨4 * k₀, by positivity, ?_⟩
  intro n b hn μ ζ S hμ _hb_log hS_le m hm β
  have : IsProbabilityMeasure μ := hμ.1.1
  rcases onePlusBeta_weak_params hn hμ hS_le with ⟨_, _, hC, hp, hC1, hC3, hb_ge, hconst⟩
  have hbase := hbound hn hμ hC hb_ge (isAdaptiveBatchPolicy_constBatchPolicy b hp)
    (fun _ _ ↦ hC1) (fun _ _ ↦ hC3) hm
  refine hbase.trans (measureReal_mono fun ω hω ↦ ?_)
  rw [Set.mem_ofPred_eq] at hω ⊢
  dsimp only [β]
  rw [stepGap_eq_stepSortedLoad_zero, ← hconst k₀]
  exact (le_abs_self _).trans (hω ⟨0, hn⟩)

/-- **Corollary 3.2 with random tie-breaking (Remark 3.5, lines 438–443 and 581–583)**:
for `b ≥ n * log n`, any `Finite-MGF(ζ, S)` weight distribution with `S ∈ [1, b / (4n)]`, and
the `(1 + β)`-process with `β = √(4 * S * n / b)` and random tie-breaking
`tieBrokenPolicy hn b (onePlusBetaVec n β)`, at any step `m` divisible by `b`,
`P[Gap(m) ≤ k * √(S * b / n) * log n] ≥ 1 - n ^ (-2)` for a universal constant `k > 0`. -/
theorem cor_weak_bound_tieBroken :
    ∃ k : ℝ, 0 < k ∧
      ∀ {n b : ℕ} (hn : 0 < n) {μ : Measure ℝ} {ζ S : ℝ},
        IsFiniteMgfDist μ ζ S →
        (n : ℝ) * Real.log (n : ℝ) ≤ (b : ℝ) →
        S ≤ (b : ℝ) / (4 * (n : ℝ)) →
        ∀ {m : ℕ}, b ∣ m →
        let β : ℝ := Real.sqrt (4 * S * (n : ℝ) / (b : ℝ))
        1 - (n : ℝ) ^ (-2 : ℝ) ≤
          (allocMeasure μ).real
            {ω : AllocTraj |
              stepGap hn b (tieBrokenPolicy hn b (onePlusBetaVec n β)) m ω ≤
                k * Real.sqrt (S * (b : ℝ) / (n : ℝ)) * Real.log (n : ℝ)} := by
  rcases thm_herd_weak_gap_bound_tieBroken (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num) with
    ⟨k₀, hk₀, hbound⟩
  refine ⟨4 * k₀, by positivity, ?_⟩
  intro n b hn μ ζ S hμ _hb_log hS_le m hm β
  have : IsProbabilityMeasure μ := hμ.1.1
  rcases onePlusBeta_weak_params hn hμ hS_le with ⟨_, _, _, hp, hC1, hC3, hb_ge, hconst⟩
  have hbase := hbound hn hμ hp hC1 hC3 hb_ge hm
  refine hbase.trans (measureReal_mono fun ω hω ↦ ?_)
  rw [Set.mem_ofPred_eq] at hω ⊢
  dsimp only [β]
  rw [stepGap_eq_stepSortedLoad_zero, ← hconst k₀]
  exact (le_abs_self _).trans (hω ⟨0, hn⟩)

end Papers.arxiv_2302_04399
