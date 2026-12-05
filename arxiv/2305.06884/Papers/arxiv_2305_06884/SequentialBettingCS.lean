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
public import Papers.arxiv_2305_06884.WoRSpaceModel

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.Tactic.FinCases

/-!
# Betting-Based Confidence Sequences, `ApproxKelly`, Logical Bounds, and Combined RLFA

Formalization of Sections 2, 2.1, and 2.2 of `arXiv:2305.06884v1`:

- **Betting wealth process**: `worWealth` (`W_t(m)`, frozen after
  `N`), identification with `bettingWealthProcess`, adaptedness, nonnegativity, and
  test-martingale / e-process / unit-expectation theorems at `m = m*`.
- **Nonnegativity bound & line-234 erratum**: repaired bound
  `one_add_bet_mul_nonneg_of_le_inv_worRemMean` (`0 ≤ bet` and `μ_t(m) ≤ 0 ∨ bet ≤ 1 / μ_t(m)`)
  and `N = 2` counterexample `counterexample_bet_le_inv_support_max` refuting the printed
  support-max upper bound `λ_t(m) ∈ [0, 1 / u_t(m)]` in line 234 of `main_arxiv.tex`.
- **Type-I error, betting CS, and RLFA (`prop:type-I`, `eq:conf-seq-def-1`, `thm:CSthm`)**:
  `prop_type_I`, `prop_type_I_Icc`, `bettingCS`, `bettingCS_isAuditConfidenceSeq`,
  `bettingCS_isRLFA`.
- **Sequential `ApproxKelly` (Section 2.1)**: `worPayoffDev`, `worOneStepGrowth`,
  `worQuadGrowthBound`, `sum_worQuadGrowthBound_le_clampedKellyBet`, `worApproxKellyRatio`,
  `worApproxKellyBet`, safe predictable rescaling `safeApproxKellyScale` / `safeApproxKellyBet`,
  `isTestMartingale_safeApproxKelly`, and concrete `benchmarkPropMMeasure` witness.
- **Logical & combined CS (Section 2.2, `subsec:logical-CS`, `eq:combined-conf-seq`)**:
  `logicalLower`, `logicalUpper`, `logicalCS`, `logicalCS_isAuditConfidenceSeq`,
  `setWidth_logicalCS`, `combinedCS`, `combinedCS_isAuditConfidenceSeq`,
  `combinedCS_isRLFA_of_empty_horizon`, and `benchmark_combinedCS_isRLFA`.

## Main declarations

- `Papers.arxiv_2305_06884.worWealth`,
  `Papers.arxiv_2305_06884.isTestMartingale_worWealth`,
  `Papers.arxiv_2305_06884.one_add_bet_mul_nonneg_of_le_inv_worRemMean`,
  `Papers.arxiv_2305_06884.counterexample_bet_le_inv_support_max`.
- `Papers.arxiv_2305_06884.prop_type_I`, `Papers.arxiv_2305_06884.prop_type_I_Icc`,
  `Papers.arxiv_2305_06884.bettingCS`, `Papers.arxiv_2305_06884.bettingCS_isAuditConfidenceSeq`,
  `Papers.arxiv_2305_06884.bettingCS_isRLFA`.
- `Papers.arxiv_2305_06884.worPayoffDev`, `Papers.arxiv_2305_06884.worOneStepGrowth`,
  `Papers.arxiv_2305_06884.worQuadGrowthBound`, `Papers.arxiv_2305_06884.worApproxKellyRatio`,
  `Papers.arxiv_2305_06884.worApproxKellyBet`, `Papers.arxiv_2305_06884.safeApproxKellyBet`,
  `Papers.arxiv_2305_06884.isTestMartingale_safeApproxKelly`.
- `Papers.arxiv_2305_06884.logicalLower`, `Papers.arxiv_2305_06884.logicalUpper`,
  `Papers.arxiv_2305_06884.logicalCS`, `Papers.arxiv_2305_06884.combinedCS`,
  `Papers.arxiv_2305_06884.combinedCS_isAuditConfidenceSeq`,
  `Papers.arxiv_2305_06884.combinedCS_isRLFA_of_empty_horizon`.

## Source correspondence

From `tex/main_arxiv.tex`:

- `\label{eq:wealth-process-0}`,
  `\label{thm:CSthm}` (Section 2, lines 226–255): `worWealth`, `isTestMartingale_worWealth`,
  `one_add_bet_mul_nonneg_of_le_inv_worRemMean`, `counterexample_bet_le_inv_support_max`,
  `prop_type_I`, `bettingCS`, `bettingCS_isAuditConfidenceSeq`, `bettingCS_isRLFA`.
- `\label{sec:powerful-bet-strat}`,
  `\label{eq:approx-kelly}` (Section 2.1, lines 266–297): `worOneStepGrowth`,
  `worQuadGrowthBound`, `sum_worQuadGrowthBound_le_clampedKellyBet`, `worApproxKellyRatio`,
  `worApproxKellyBet`, `safeApproxKellyBet`, `isTestMartingale_safeApproxKelly`.
- `\label{subsec:logical-CS}`, `\label{eq:combined-conf-seq}` (Section 2.2, lines 299–313):
  `logicalLower`, `logicalUpper`, `logicalCS`, `logicalCS_isAuditConfidenceSeq`, `combinedCS`,
  `combinedCS_isAuditConfidenceSeq`, `combinedCS_isRLFA_of_empty_horizon`.

## Formalization Notes

- Section 2 (line 234 of `main_arxiv.tex`) states `λ_t(m) ∈ [0, 1 / u_t(m)]`, where `u_t(m)` is
  the largest support value of `Z_t - μ_t(m)`. Since `Z_t ≥ 0` only gives
  `Z_t - μ_t(m) ≥ -μ_t(m)`, nonnegativity on all outcomes requires `λ_t(m) ≤ 1 / μ_t(m)` when
  `μ_t(m) > 0` (`one_add_bet_mul_nonneg_of_le_inv_worRemMean`); when `0 < u_t(m) < μ_t(m)` and
  `P(Z_t = 0) > 0`, `λ_t(m) = 1 / u_t(m)` yields negative wealth with positive probability
  (`counterexample_bet_le_inv_support_max`).
-/

@[expose] public section

open Filter Function MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2305_06884

noncomputable section

/-! ### 1. Betting wealth process and test-martingale theorem -/

/-- Sequential betting wealth process `W_t(m)` starting at `W_0(m) = 1`, updating via
`W_{t+1}(m) = W_t(m) * (1 + bet (t+1) ω * (Z_{t+1} - μ_{t+1}(m)))` for `t < N`, and frozen for
`t ≥ N`. -/
def worWealth {N : ℕ} {Ω : Type*} (pop : AuditPopulation N) (I : ℕ → Ω → Fin N)
    (q : ℕ → Ω → Fin N → ℝ) (bet : ℕ → Ω → ℝ) (m : ℝ) : ℕ → Ω → ℝ
  | 0, _ => 1
  | t + 1, ω =>
    if t < N then
      worWealth pop I q bet m t ω *
        (1 + bet (t + 1) ω * (worObs pop I q (t + 1) ω - worRemMean pop I (t + 1) ω m))
    else
      worWealth pop I q bet m t ω

/-- Definitional recursion for `worWealth`. -/
lemma worWealth_def {N : ℕ} {Ω : Type*} (pop : AuditPopulation N) (I : ℕ → Ω → Fin N)
    (q : ℕ → Ω → Fin N → ℝ) (bet : ℕ → Ω → ℝ) (m : ℝ) (t : ℕ) (ω : Ω) :
    worWealth pop I q bet m t ω = match t with
      | 0 => 1
      | k + 1 => if k < N then worWealth pop I q bet m k ω *
          (1 + bet (k + 1) ω * (worObs pop I q (k + 1) ω - worRemMean pop I (k + 1) ω m))
        else worWealth pop I q bet m k ω := by
  cases t <;> rfl

/-- Initial unit wealth `W_0(m) = 1`. -/
@[simp, grind =]
lemma worWealth_zero {N : ℕ} {Ω : Type*} (pop : AuditPopulation N) (I : ℕ → Ω → Fin N)
    (q : ℕ → Ω → Fin N → ℝ) (bet : ℕ → Ω → ℝ) (m : ℝ) (ω : Ω) :
    worWealth pop I q bet m 0 ω = 1 :=
  rfl

/-- Successor recurrence for `worWealth`. -/
lemma worWealth_succ {N : ℕ} {Ω : Type*} (pop : AuditPopulation N) (I : ℕ → Ω → Fin N)
    (q : ℕ → Ω → Fin N → ℝ) (bet : ℕ → Ω → ℝ) (m : ℝ) (t : ℕ) (ω : Ω) :
    worWealth pop I q bet m (t + 1) ω = if t < N then worWealth pop I q bet m t ω *
        (1 + bet (t + 1) ω * (worObs pop I q (t + 1) ω - worRemMean pop I (t + 1) ω m))
      else worWealth pop I q bet m t ω :=
  rfl

/-- Multiplicative update for `worWealth` when `t + 1 ≤ N`. -/
theorem worWealth_succ_of_le {N : ℕ} {Ω : Type*} (pop : AuditPopulation N) (I : ℕ → Ω → Fin N)
    (q : ℕ → Ω → Fin N → ℝ) (bet : ℕ → Ω → ℝ) (m : ℝ) {t : ℕ} (ht : t + 1 ≤ N) (ω : Ω) :
    worWealth pop I q bet m (t + 1) ω = worWealth pop I q bet m t ω *
      (1 + bet (t + 1) ω * (worObs pop I q (t + 1) ω - worRemMean pop I (t + 1) ω m)) := by
  rw [worWealth_succ, ite_eq_left_iff.mpr fun h ↦ by omega]

/-- For `N ≤ t`, `worWealth` stays frozen at its horizon value `worWealth ... N ω`. -/
theorem worWealth_eq_of_ge {N : ℕ} {Ω : Type*} (pop : AuditPopulation N) (I : ℕ → Ω → Fin N)
    (q : ℕ → Ω → Fin N → ℝ) (bet : ℕ → Ω → ℝ) (m : ℝ) {t : ℕ} (ht : N ≤ t) (ω : Ω) :
    worWealth pop I q bet m t ω = worWealth pop I q bet m N ω := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc, worWealth_succ, ite_eq_right_iff.mpr fun h ↦ by omega,
      ih (Nat.le_add_right N k)]

/-- Explicit product representation of `worWealth` for `t ≤ N`. -/
theorem worWealth_eq_prod {N : ℕ} {Ω : Type*} (pop : AuditPopulation N) (I : ℕ → Ω → Fin N)
    (q : ℕ → Ω → Fin N → ℝ) (bet : ℕ → Ω → ℝ) (m : ℝ) {t : ℕ} (ht : t ≤ N) (ω : Ω) :
    worWealth pop I q bet m t ω = ∏ j ∈ Finset.Icc 1 t,
      (1 + bet j ω * (worObs pop I q j ω - worRemMean pop I j ω m)) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hIcc : Finset.Icc 1 (t + 1) = insert (t + 1) (Finset.Icc 1 t) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [worWealth_succ_of_le pop I q bet m ht, ih (Nat.le_of_succ_le ht),
      hIcc, Finset.prod_insert (by simp), mul_comm]

/-- Identification of `worWealth` with `ProbabilityTheory.bettingWealthProcess` via `worStepEst`
and `worObs_sub_worRemMean`. -/
theorem worWealth_eq_bettingWealthProcess {N : ℕ} {Ω : Type*} (pop : AuditPopulation N)
    (I : ℕ → Ω → Fin N) (q : ℕ → Ω → Fin N → ℝ) (bet : ℕ → Ω → ℝ) (m : ℝ) :
    worWealth pop I q bet m = bettingWealthProcess
      (fun k ω ↦ if k < N then worStepEst pop I q (k + 1) ω else m)
      (fun k ω ↦ if k < N then bet (k + 1) ω else 0) m := by
  funext t ω
  induction t with
  | zero => simp
  | succ t ih =>
    rw [bettingWealthProcess_succ, ← ih, worWealth_succ]
    by_cases ht : t < N <;> simp [ht]

/-- Strong `ℱ`-adaptedness of `worWealth` under `IsSequentialWoRSampling` and predictable
stakes. -/
theorem worWealth_stronglyAdapted {N : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} {pop : AuditPopulation N} {I : ℕ → Ω → Fin N}
    {q : ℕ → Ω → Fin N → ℝ} {bet : ℕ → Ω → ℝ} {m : ℝ}
    (hWoR : IsSequentialWoRSampling ℱ P I q)
    (hbet : ∀ t ∈ Finset.Icc 1 N, StronglyMeasurable[ℱ (t - 1)] (bet t)) :
    StronglyAdapted ℱ (worWealth pop I q bet m) := by
  rw [worWealth_eq_bettingWealthProcess]
  refine stronglyAdapted_bettingWealthProcess (fun k ↦ ?_) (fun k ↦ ?_)
  · by_cases hk : k < N
    · simpa only [hk, ↓reduceIte] using
        worStepEst_stronglyMeasurable (pop := pop) hWoR (Finset.mem_Icc.mpr ⟨Nat.succ_pos k, hk⟩)
    · simpa only [hk, ↓reduceIte] using stronglyMeasurable_const
  · by_cases hk : k < N
    · simpa only [hk, ↓reduceIte, Nat.add_sub_cancel] using
        hbet (k + 1) (Finset.mem_Icc.mpr ⟨Nat.succ_pos k, hk⟩)
    · simpa only [hk, ↓reduceIte] using stronglyMeasurable_const

/-- Almost-everywhere nonnegativity of `worWealth` when one-step factors on `[1, N]` are `P`-a.e.
nonnegative. -/
theorem worWealth_nonneg_of_ae {N : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {pop : AuditPopulation N} {I : ℕ → Ω → Fin N} {q : ℕ → Ω → Fin N → ℝ}
    {bet : ℕ → Ω → ℝ} {m : ℝ} (hfac : ∀ t ∈ Finset.Icc 1 N,
      0 ≤ᵐ[P] fun ω ↦ 1 + bet t ω * (worObs pop I q t ω - worRemMean pop I t ω m)) (t : ℕ) :
    0 ≤ᵐ[P] worWealth pop I q bet m t := by
  rw [worWealth_eq_bettingWealthProcess]
  refine ae_nonneg_bettingWealthProcess (fun k ↦ ?_) t
  by_cases hk : k < N
  · simpa only [hk, ↓reduceIte, worObs_sub_worRemMean] using
      hfac (k + 1) (Finset.mem_Icc.mpr ⟨Nat.succ_pos k, hk⟩)
  · exact Eventually.of_forall fun ω ↦ by simp [hk]

section WealthMartingale

variable {N : ℕ} [NeZero N] {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ}
  {P : Measure Ω} [IsProbabilityMeasure P] {pop : AuditPopulation N} {I : ℕ → Ω → Fin N}
  {q : ℕ → Ω → Fin N → ℝ} {bet : ℕ → Ω → ℝ}

/-- **Test martingale theorem for `worWealth` at `m = pop.mStar`**. -/
theorem isTestMartingale_worWealth (hWoR : IsSequentialWoRSampling ℱ P I q)
    (hsupp : ∀ t ∈ Finset.Icc 1 N,
      ∀ᵐ ω ∂P, ∀ i ∈ remainingIndices I t ω, pop.weight i * pop.f i ≠ 0 → q t ω i ≠ 0)
    (hbet_meas : ∀ t ∈ Finset.Icc 1 N, StronglyMeasurable[ℱ (t - 1)] (bet t))
    (hbet_fac : ∀ t ∈ Finset.Icc 1 N, 0 ≤ᵐ[P] fun ω ↦
      1 + bet t ω * (worObs pop I q t ω - worRemMean pop I t ω pop.mStar)) :
    IsTestMartingale (worWealth pop I q bet pop.mStar) ℱ P := by
  rw [worWealth_eq_bettingWealthProcess]
  refine isTestMartingale_bettingWealthProcess (fun k ↦ ?_) (fun k ↦ ?_) (fun k ↦ ?_)
    (fun k ↦ ?_) (fun k ↦ ?_) <;> by_cases hk : k < N
  · simpa only [hk, ↓reduceIte] using
      worStepEst_stronglyMeasurable (pop := pop) hWoR (Finset.mem_Icc.mpr ⟨Nat.succ_pos k, hk⟩)
  · simpa only [hk, ↓reduceIte] using stronglyMeasurable_const
  · simpa only [hk, ↓reduceIte] using
      integrable_worStepEst (pop := pop) hWoR (Finset.mem_Icc.mpr ⟨Nat.succ_pos k, hk⟩)
  · simpa only [hk, ↓reduceIte] using integrable_const pop.mStar
  · simpa only [hk, ↓reduceIte, Nat.add_sub_cancel] using
      hbet_meas (k + 1) (Finset.mem_Icc.mpr ⟨Nat.succ_pos k, hk⟩)
  · simpa only [hk, ↓reduceIte] using stronglyMeasurable_const
  · simpa only [hk, ↓reduceIte, worObs_sub_worRemMean] using
      hbet_fac (k + 1) (Finset.mem_Icc.mpr ⟨Nat.succ_pos k, hk⟩)
  · exact Eventually.of_forall fun ω ↦ by simp [hk]
  · have hk1 : k + 1 ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨Nat.succ_pos k, hk⟩
    have hce := condExp_worStepEst_eq hWoR hk1 (hsupp (k + 1) hk1)
    rw [Nat.add_sub_cancel] at hce
    filter_upwards [hce] with ω hω
    simpa only [hk, ↓reduceIte] using hω
  · filter_upwards with ω
    simp only [hk, ↓reduceIte]
    exact congrFun (condExp_const (ℱ.le k) pop.mStar) ω

/-- `worWealth` at `pop.mStar` is a test supermartingale under the hypotheses of
`isTestMartingale_worWealth`. -/
theorem isTestSupermartingale_worWealth (hWoR : IsSequentialWoRSampling ℱ P I q)
    (hsupp : ∀ t ∈ Finset.Icc 1 N,
      ∀ᵐ ω ∂P, ∀ i ∈ remainingIndices I t ω, pop.weight i * pop.f i ≠ 0 → q t ω i ≠ 0)
    (hbet_meas : ∀ t ∈ Finset.Icc 1 N, StronglyMeasurable[ℱ (t - 1)] (bet t))
    (hbet_fac : ∀ t ∈ Finset.Icc 1 N, 0 ≤ᵐ[P] fun ω ↦
      1 + bet t ω * (worObs pop I q t ω - worRemMean pop I t ω pop.mStar)) :
    IsTestSupermartingale (worWealth pop I q bet pop.mStar) ℱ P :=
  (isTestMartingale_worWealth hWoR hsupp hbet_meas hbet_fac).isTestSupermartingale

/-- `worWealth` at `pop.mStar` is an e-process under the hypotheses of
`isTestMartingale_worWealth`. -/
theorem isEProcess_worWealth (hWoR : IsSequentialWoRSampling ℱ P I q)
    (hsupp : ∀ t ∈ Finset.Icc 1 N,
      ∀ᵐ ω ∂P, ∀ i ∈ remainingIndices I t ω, pop.weight i * pop.f i ≠ 0 → q t ω i ≠ 0)
    (hbet_meas : ∀ t ∈ Finset.Icc 1 N, StronglyMeasurable[ℱ (t - 1)] (bet t))
    (hbet_fac : ∀ t ∈ Finset.Icc 1 N, 0 ≤ᵐ[P] fun ω ↦
      1 + bet t ω * (worObs pop I q t ω - worRemMean pop I t ω pop.mStar)) :
    IsEProcess (worWealth pop I q bet pop.mStar) ℱ P :=
  (isTestMartingale_worWealth hWoR hsupp hbet_meas hbet_fac).isEProcess

/-- At `m = pop.mStar`, `worWealth pop I q bet pop.mStar t` has unit expectation at every `t`. -/
theorem integral_worWealth_eq_one (hWoR : IsSequentialWoRSampling ℱ P I q)
    (hsupp : ∀ t ∈ Finset.Icc 1 N,
      ∀ᵐ ω ∂P, ∀ i ∈ remainingIndices I t ω, pop.weight i * pop.f i ≠ 0 → q t ω i ≠ 0)
    (hbet_meas : ∀ t ∈ Finset.Icc 1 N, StronglyMeasurable[ℱ (t - 1)] (bet t))
    (hbet_fac : ∀ t ∈ Finset.Icc 1 N, 0 ≤ᵐ[P] fun ω ↦
      1 + bet t ω * (worObs pop I q t ω - worRemMean pop I t ω pop.mStar)) (t : ℕ) :
    ∫ ω, worWealth pop I q bet pop.mStar t ω ∂P = 1 :=
  (isTestMartingale_worWealth hWoR hsupp hbet_meas hbet_fac).integral_eq_one t

end WealthMartingale

/-! ### 2. Wealth nonnegativity condition and line-234 support-max counterexample -/

/-- **Repaired nonnegativity bound**: if `0 ≤ obs`, `0 ≤ bet`, and `rem ≤ 0 ∨ bet ≤ 1 / rem`, then
`0 ≤ 1 + bet * (obs - rem)`. -/
theorem one_add_bet_mul_nonneg_of_le_inv_rem {obs rem bet : ℝ}
    (hobs : 0 ≤ obs) (hbet : 0 ≤ bet) (hupper : rem ≤ 0 ∨ bet ≤ 1 / rem) :
    0 ≤ 1 + bet * (obs - rem) := by
  have hlow : 1 - bet * rem ≤ 1 + bet * (obs - rem) := by
    have : 0 ≤ bet * obs := mul_nonneg hbet hobs
    linarith
  refine le_trans ?_ hlow
  rcases hupper with hrem | hle
  · linarith [mul_nonpos_of_nonneg_of_nonpos hbet hrem]
  · rcases le_or_gt rem 0 with hrem | hrem
    · linarith [mul_nonpos_of_nonneg_of_nonpos hbet hrem]
    · linarith [(le_div_iff₀ hrem).mp hle]

/-- Specialization of `one_add_bet_mul_nonneg_of_le_inv_rem` to `worObs` and `worRemMean`. -/
theorem one_add_bet_mul_nonneg_of_le_inv_worRemMean {N : ℕ} [NeZero N] {Ω : Type*}
    (pop : AuditPopulation N) (I : ℕ → Ω → Fin N) (q : ℕ → Ω → Fin N → ℝ)
    (bet : ℕ → Ω → ℝ) {t : ℕ} {ω : Ω} {m : ℝ} (hq : ∀ i, 0 ≤ q t ω i) (hbet : 0 ≤ bet t ω)
    (hupper : worRemMean pop I t ω m ≤ 0 ∨ bet t ω ≤ 1 / worRemMean pop I t ω m) :
    0 ≤ 1 + bet t ω * (worObs pop I q t ω - worRemMean pop I t ω m) :=
  one_add_bet_mul_nonneg_of_le_inv_rem
    (stepObs_nonneg (txWeight_nonneg pop.m_pos _) (pop.f_mem _).1 (hq _)) hbet hupper

/-- Two-transaction audit population (`M = ![1, 1]`, `f = ![0, 1]`, `m* = 1/2`) refuting the
line-234 support-maximum betting upper bound. -/
def counterexampleSupportMaxPop : AuditPopulation 2 where
  M := ![1, 1]
  f := ![0, 1]
  m_pos i := by fin_cases i <;> norm_num
  f_mem i := by fin_cases i <;> norm_num

/-- Adaptive `N = 2` WoR sampling rule drawing `0` with probability `1 / 3` and `1` with
probability `2 / 3` at step `1`, and uniformly on the remaining singleton at step `2`. -/
def counterexampleSupportMaxRule (k : ℕ) (p : Fin k → Fin 2) : Fin 2 → ℝ :=
  match k with
  | 0 => ![1 / 3, 2 / 3]
  | _ + 1 => uniformRemainingDist (Finset.univ \ Finset.univ.image p)

/-- `counterexampleSupportMaxRule` satisfies `IsAdaptiveWoRRule 2`. -/
theorem isAdaptiveWoRRule_counterexampleSupportMaxRule :
    IsAdaptiveWoRRule 2 counterexampleSupportMaxRule := by
  intro k hk p _
  rcases k with _ | k
  · have himg : (Finset.univ : Finset (Fin 2)) \ Finset.univ.image p = Finset.univ := by
      ext x; simp
    rw [himg]
    refine ⟨fun i ↦ ?_, fun i hi ↦ absurd (Finset.mem_univ i) hi, ?_⟩
    · fin_cases i <;> norm_num [counterexampleSupportMaxRule]
    · simp [counterexampleSupportMaxRule, Fin.sum_univ_two]; norm_num
  · have hcard : (Finset.univ.image p).card < (Finset.univ : Finset (Fin 2)).card := by
      calc (Finset.univ.image p).card ≤ (Finset.univ : Finset (Fin (k + 1))).card :=
            Finset.card_image_le
        _ = k + 1 := Finset.card_fin (k + 1)
        _ < 2 := hk
        _ = (Finset.univ : Finset (Fin 2)).card := (Finset.card_fin 2).symm
    obtain ⟨x, hx⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
    exact isRemainingDist_uniformRemainingDist ⟨x, Finset.mem_sdiff.mpr hx⟩

/-- **Counterexample to the line-234 support-max betting bound**: at `t = 1`, `m = m* = 1/2`,
`u_1(m*) = 1/4 > 0`, and constant bet `λ_1 = 4 = 1 / u_1(m*)`, `P.real {ω | W_1(m*) < 0} = 1 / 3`.
-/
theorem counterexample_bet_le_inv_support_max :
    let pop := counterexampleSupportMaxPop
    let hrule := isAdaptiveWoRRule_counterexampleSupportMaxRule
    let P := worSpaceMeasure counterexampleSupportMaxRule hrule
    let I := worSpaceIndex 2
    let q := worSpaceStrategy 2 counterexampleSupportMaxRule
    let bet : ℕ → WoRSpace 2 → ℝ := fun _ _ ↦ 4
    let u₁ : ℝ := 1 / 4
    pop.mStar = 1 / 2 ∧ 0 < u₁ ∧ (∀ ω : WoRSpace 2,
      (∀ i : Fin 2, 0 < q 1 ω i →
        stepObs pop.weight pop.f (q 1 ω) i - worRemMean pop I 1 ω pop.mStar ≤ u₁) ∧
      (∃ i : Fin 2, 0 < q 1 ω i ∧
        stepObs pop.weight pop.f (q 1 ω) i - worRemMean pop I 1 ω pop.mStar = u₁) ∧
      bet 1 ω = 1 / u₁) ∧
      IsSequentialWoRSampling (worSpaceFiltration 2) P I q ∧
      P.real {ω | worWealth pop I q bet pop.mStar 1 ω < 0} = 1 / 3 ∧
      0 < P.real {ω | worWealth pop I q bet pop.mStar 1 ω < 0} := by
  dsimp only
  have hmstar : counterexampleSupportMaxPop.mStar = 1 / 2 := by
    simp [AuditPopulation.mStar_def, AuditPopulation.weight_def, trueMisstatedFrac_def,
      txWeight_def, totalMonetaryValue_def, counterexampleSupportMaxPop, Fin.sum_univ_two]
    norm_num
  have hobs_eval (i : Fin 2) :
      stepObs counterexampleSupportMaxPop.weight counterexampleSupportMaxPop.f
        ![1 / 3, 2 / 3] i = ![0, 3 / 4] i := by
    fin_cases i <;>
      simp [stepObs_def, counterexampleSupportMaxPop, AuditPopulation.weight_def, txWeight_def,
        totalMonetaryValue_def, Fin.sum_univ_two]; norm_num
  have hq_eval (ω : WoRSpace 2) :
      worSpaceStrategy 2 counterexampleSupportMaxRule 1 ω = ![1 / 3, 2 / 3] := rfl
  have hprob :
      (worSpaceMeasure counterexampleSupportMaxRule
          isAdaptiveWoRRule_counterexampleSupportMaxRule).real
        {ω | worWealth counterexampleSupportMaxPop (worSpaceIndex 2)
          (worSpaceStrategy 2 counterexampleSupportMaxRule) (fun _ _ ↦ 4)
          counterexampleSupportMaxPop.mStar 1 ω < 0} = 1 / 3 := by
    let ω₀ : WoRSpace 2 := ⟨![0, 1], fun a b h ↦ by fin_cases a <;> fin_cases b <;> simp_all⟩
    have hneg_set : {ω : WoRSpace 2 | worWealth counterexampleSupportMaxPop (worSpaceIndex 2)
        (worSpaceStrategy 2 counterexampleSupportMaxRule) (fun _ _ ↦ 4)
        counterexampleSupportMaxPop.mStar 1 ω < 0} = {ω₀} := by
      ext ω
      simp only [mem_ofPred_eq, Set.mem_singleton_iff]
      have hwealth : worWealth counterexampleSupportMaxPop (worSpaceIndex 2)
          (worSpaceStrategy 2 counterexampleSupportMaxRule) (fun _ _ ↦ 4)
          counterexampleSupportMaxPop.mStar 1 ω =
          1 + 4 * (![0, 3 / 4] (ω.1 0) - 1 / 2) := by
        rw [worWealth_succ_of_le _ _ _ _ _ (by decide), worWealth_zero, one_mul, worObs_def,
          worRemMean_def, Finset.Ico_self, Finset.sum_empty, sub_zero, hmstar, hq_eval,
          worSpaceIndex_of_mem le_rfl (by decide), hobs_eval]
        rfl
      rw [hwealth]
      constructor
      · intro hlt
        have h0 : ω.1 0 = 0 := by
          by_contra hne
          have h1 : ω.1 0 = 1 := Fin.ext (by
            have := (ω.1 0).2; have : (ω.1 0).1 ≠ 0 := fun h ↦ hne (Fin.ext h); omega)
          rw [h1] at hlt; norm_num at hlt
        have h1 : ω.1 1 = 1 := by
          have hne : ω.1 1 ≠ ω.1 0 := fun h ↦ absurd (ω.2 h) (by decide)
          have := (ω.1 1).2; rw [h0] at hne
          exact Fin.ext (by have : (ω.1 1).1 ≠ 0 := fun h ↦ hne (Fin.ext h); omega)
        ext i; fin_cases i <;> simp [ω₀, h0, h1]
      · rintro rfl; change 1 + 4 * ((![0, 3 / 4] (0 : Fin 2) : ℝ) - 1 / 2) < 0; norm_num
    have hmass : worSpaceMeasure counterexampleSupportMaxRule
        isAdaptiveWoRRule_counterexampleSupportMaxRule {ω₀} =
        ENNReal.ofReal (worSpaceWeight counterexampleSupportMaxRule ω₀) := by
      change (worSpacePMF counterexampleSupportMaxRule
        isAdaptiveWoRRule_counterexampleSupportMaxRule).toMeasure {ω₀} = _
      rw [PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _)]
      exact PMF.ofFintype_apply _ ω₀
    have hp0 : worSpacePrefix 2 0 ω₀ = Fin.elim0 := by ext j; exact j.elim0
    have hp1 : worSpacePrefix 2 1 ω₀ = ![0] := by ext j; fin_cases j; rfl
    have hw_eq : worSpaceWeight counterexampleSupportMaxRule ω₀ = 1 / 3 := by
      change (∏ k : Fin 2, counterexampleSupportMaxRule k.1
        (worSpacePrefix 2 k.1 ω₀) (ω₀.1 k)) = 1 / 3
      rw [Fin.prod_univ_two]
      change (counterexampleSupportMaxRule 0 (worSpacePrefix 2 0 ω₀) (ω₀.1 0)) *
        (counterexampleSupportMaxRule 1 (worSpacePrefix 2 1 ω₀) (ω₀.1 1)) = 1 / 3
      rw [hp0, hp1]
      change (1 / 3 : ℝ) * uniformRemainingDist ((Finset.univ : Finset (Fin 2)) \
        Finset.univ.image (![0] : Fin 1 → Fin 2)) 1 = 1 / 3
      have h1mem : (1 : Fin 2) ∈ (Finset.univ : Finset (Fin 2)) \
          Finset.univ.image (![0] : Fin 1 → Fin 2) := by decide
      have hcard : ((Finset.univ : Finset (Fin 2)) \
          Finset.univ.image (![0] : Fin 1 → Fin 2)).card = 1 := by decide
      rw [uniformRemainingDist_of_mem h1mem, hcard]; norm_num
    rw [hneg_set, measureReal_def, hmass, hw_eq, ENNReal.toReal_ofReal (by norm_num)]
  refine ⟨hmstar, by norm_num, fun ω ↦ ?_,
    isSequentialWoRSampling_worSpaceMeasure _ isAdaptiveWoRRule_counterexampleSupportMaxRule,
    hprob, by linarith⟩
  refine ⟨fun i _ ↦ ?_, ⟨1, ?_, ?_⟩, by norm_num⟩
  · rw [hq_eval, worRemMean_def, Finset.Ico_self, Finset.sum_empty, sub_zero, hmstar, hobs_eval]
    fin_cases i <;> norm_num
  · rw [hq_eval]; norm_num
  · rw [hq_eval, worRemMean_def, Finset.Ico_self, Finset.sum_empty, sub_zero, hmstar, hobs_eval]
    norm_num

/-! ### 3. Type-I error control, betting confidence sequence, and RLFA -/

section BettingConfidenceSequence

variable {N : ℕ} [NeZero N] {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ}
  {P : Measure Ω} [IsProbabilityMeasure P] {pop : AuditPopulation N} {I : ℕ → Ω → Fin N}
  {q : ℕ → Ω → Fin N → ℝ}

/-- **Type-I error control (`prop:type-I`)**: `P(∃ t ≥ 1, W_t(m*) ≥ 1 / δ) ≤ δ`. -/
theorem prop_type_I {bet : ℕ → Ω → ℝ} (hWoR : IsSequentialWoRSampling ℱ P I q)
    (hsupp : ∀ t ∈ Finset.Icc 1 N,
      ∀ᵐ ω ∂P, ∀ i ∈ remainingIndices I t ω, pop.weight i * pop.f i ≠ 0 → q t ω i ≠ 0)
    (hbet_meas : ∀ t ∈ Finset.Icc 1 N, StronglyMeasurable[ℱ (t - 1)] (bet t))
    (hbet_fac : ∀ t ∈ Finset.Icc 1 N, 0 ≤ᵐ[P] fun ω ↦
      1 + bet t ω * (worObs pop I q t ω - worRemMean pop I t ω pop.mStar))
    {δ : ℝ} (hδ : 0 < δ) :
    P.real {ω | ∃ t ≥ 1, 1 / δ ≤ worWealth pop I q bet pop.mStar t ω} ≤ δ := by
  have hsub : {ω | ∃ t ≥ 1, 1 / δ ≤ worWealth pop I q bet pop.mStar t ω} ⊆
      {ω | ∃ t : ℕ, 1 / δ ≤ worWealth pop I q bet pop.mStar t ω} :=
    fun _ ⟨t, _, ht⟩ ↦ ⟨t, ht⟩
  exact (measureReal_mono hsub).trans
    ((isEProcess_worWealth hWoR hsupp hbet_meas hbet_fac).measureReal_exists_one_div_le hδ)

/-- Finite-horizon version of `prop:type-I` on `t ∈ Finset.Icc 1 N`. -/
theorem prop_type_I_Icc {bet : ℕ → Ω → ℝ} (hWoR : IsSequentialWoRSampling ℱ P I q)
    (hsupp : ∀ t ∈ Finset.Icc 1 N,
      ∀ᵐ ω ∂P, ∀ i ∈ remainingIndices I t ω, pop.weight i * pop.f i ≠ 0 → q t ω i ≠ 0)
    (hbet_meas : ∀ t ∈ Finset.Icc 1 N, StronglyMeasurable[ℱ (t - 1)] (bet t))
    (hbet_fac : ∀ t ∈ Finset.Icc 1 N, 0 ≤ᵐ[P] fun ω ↦
      1 + bet t ω * (worObs pop I q t ω - worRemMean pop I t ω pop.mStar))
    {δ : ℝ} (hδ : 0 < δ) :
    P.real {ω | ∃ t ∈ Finset.Icc 1 N, 1 / δ ≤ worWealth pop I q bet pop.mStar t ω} ≤ δ := by
  have hsub : {ω | ∃ t ∈ Finset.Icc 1 N, 1 / δ ≤ worWealth pop I q bet pop.mStar t ω} ⊆
      {ω | ∃ t ≥ 1, 1 / δ ≤ worWealth pop I q bet pop.mStar t ω} :=
    fun _ ⟨t, ht, h⟩ ↦ ⟨t, (Finset.mem_Icc.mp ht).1, h⟩
  exact (measureReal_mono hsub).trans (prop_type_I hWoR hsupp hbet_meas hbet_fac hδ)

end BettingConfidenceSequence

/-- Betting-based `(1 - δ)`-confidence sequence:
`C_t = {m ∈ [0, 1] | W_t(m) < 1 / δ}`. -/
def bettingCS {N : ℕ} {Ω : Type*} (pop : AuditPopulation N) (I : ℕ → Ω → Fin N)
    (q : ℕ → Ω → Fin N → ℝ) (bet : ℝ → ℕ → Ω → ℝ) (δ : ℝ) (t : ℕ) (ω : Ω) : Set ℝ :=
  {m ∈ Set.Icc 0 1 | worWealth pop I q (bet m) m t ω < 1 / δ}

/-- Definitional equality for `bettingCS`. -/
lemma bettingCS_def {N : ℕ} {Ω : Type*} (pop : AuditPopulation N) (I : ℕ → Ω → Fin N)
    (q : ℕ → Ω → Fin N → ℝ) (bet : ℝ → ℕ → Ω → ℝ) (δ : ℝ) (t : ℕ) (ω : Ω) :
    bettingCS pop I q bet δ t ω =
      {m ∈ Set.Icc 0 1 | worWealth pop I q (bet m) m t ω < 1 / δ} :=
  rfl

/-- Membership characterization for `bettingCS`. -/
@[simp, grind =]
lemma mem_bettingCS_iff {N : ℕ} {Ω : Type*} {pop : AuditPopulation N} {I : ℕ → Ω → Fin N}
    {q : ℕ → Ω → Fin N → ℝ} {bet : ℝ → ℕ → Ω → ℝ} {δ : ℝ} {t : ℕ} {ω : Ω} {m : ℝ} :
    m ∈ bettingCS pop I q bet δ t ω ↔
      m ∈ Set.Icc 0 1 ∧ worWealth pop I q (bet m) m t ω < 1 / δ :=
  Iff.rfl

/-- Every `bettingCS` confidence set is contained in `Set.Icc 0 1`. -/
theorem bettingCS_subset_Icc {N : ℕ} {Ω : Type*} (pop : AuditPopulation N) (I : ℕ → Ω → Fin N)
    (q : ℕ → Ω → Fin N → ℝ) (bet : ℝ → ℕ → Ω → ℝ) (δ : ℝ) (t : ℕ) (ω : Ω) :
    bettingCS pop I q bet δ t ω ⊆ Set.Icc 0 1 :=
  fun _ hm ↦ hm.1

section BettingCSValidity

variable {N : ℕ} [NeZero N] {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ}
  {P : Measure Ω} [IsProbabilityMeasure P] {pop : AuditPopulation N} {I : ℕ → Ω → Fin N}
  {q : ℕ → Ω → Fin N → ℝ} {bet : ℝ → ℕ → Ω → ℝ}

/-- **Theorem 1 (`thm:CSthm`, confidence sequence validity)**: `bettingCS pop I q bet δ` is an
`IsAuditConfidenceSeq` for `pop.mStar` at miscoverage level `δ`. -/
theorem bettingCS_isAuditConfidenceSeq (hWoR : IsSequentialWoRSampling ℱ P I q)
    (hsupp : ∀ t ∈ Finset.Icc 1 N,
      ∀ᵐ ω ∂P, ∀ i ∈ remainingIndices I t ω, pop.weight i * pop.f i ≠ 0 → q t ω i ≠ 0)
    (hbet_meas : ∀ t ∈ Finset.Icc 1 N, StronglyMeasurable[ℱ (t - 1)] (bet pop.mStar t))
    (hbet_fac : ∀ t ∈ Finset.Icc 1 N, 0 ≤ᵐ[P] fun ω ↦
      1 + bet pop.mStar t ω * (worObs pop I q t ω - worRemMean pop I t ω pop.mStar))
    {δ : ℝ} (hδ : 0 < δ) :
    IsAuditConfidenceSeq ℱ P N (bettingCS pop I q bet δ) pop.mStar δ := by
  have hadp := worWealth_stronglyAdapted (pop := pop) (m := pop.mStar) hWoR hbet_meas
  refine ⟨fun t _ ↦ ?_, ?_⟩
  · have hset : {ω | pop.mStar ∈ bettingCS pop I q bet δ t ω} =
        {ω | worWealth pop I q (bet pop.mStar) pop.mStar t ω < 1 / δ} := by
      ext ω; simp [pop.mStar_mem_Icc]
    exact hset ▸ measurableSet_lt (hadp t).measurable measurable_const
  · have hset : {ω | ∃ t ∈ Finset.Icc 1 N, pop.mStar ∉ bettingCS pop I q bet δ t ω} =
        {ω | ∃ t ∈ Finset.Icc 1 N,
          1 / δ ≤ worWealth pop I q (bet pop.mStar) pop.mStar t ω} := by
      ext ω; simp [pop.mStar_mem_Icc, not_lt]
    exact hset ▸ prop_type_I_Icc hWoR hsupp hbet_meas hbet_fac hδ

/-- **Theorem 1 (`thm:CSthm`, RLFA guarantee)**: stopping `bettingCS` at `auditStoppingTime`
produces an `(ε, δ)`-RLFA whenever the confidence sets reach width `≤ ε` by horizon `N`. -/
theorem bettingCS_isRLFA (hWoR : IsSequentialWoRSampling ℱ P I q)
    (hsupp : ∀ t ∈ Finset.Icc 1 N,
      ∀ᵐ ω ∂P, ∀ i ∈ remainingIndices I t ω, pop.weight i * pop.f i ≠ 0 → q t ω i ≠ 0)
    (hbet_meas : ∀ t ∈ Finset.Icc 1 N, StronglyMeasurable[ℱ (t - 1)] (bet pop.mStar t))
    (hbet_fac : ∀ t ∈ Finset.Icc 1 N, 0 ≤ᵐ[P] fun ω ↦
      1 + bet pop.mStar t ω * (worObs pop I q t ω - worRemMean pop I t ω pop.mStar))
    {δ ε : ℝ} (hδ : 0 < δ)
    (hterm : ∀ ω, ∃ t ∈ Finset.Icc 1 N, setWidth (bettingCS pop I q bet δ t ω) ≤ ε) :
    IsRLFA P (fun ω ↦ bettingCS pop I q bet δ
      (auditStoppingTime N (bettingCS pop I q bet δ) ε ω) ω) pop.mStar ε δ :=
  isRLFA_stopped_of_isAuditConfidenceSeq
    (bettingCS_isAuditConfidenceSeq hWoR hsupp hbet_meas hbet_fac hδ) hterm

end BettingCSValidity

/-! ### 4. Section 2.1: Sequential `ApproxKelly` betting strategy -/

/-- Step-`t` betting payoff deviation `Z_t - μ_t(m)`. -/
def worPayoffDev {N : ℕ} {Ω : Type*} (pop : AuditPopulation N) (I : ℕ → Ω → Fin N)
    (q : ℕ → Ω → Fin N → ℝ) (m : ℝ) (t : ℕ) (ω : Ω) : ℝ :=
  worObs pop I q t ω - worRemMean pop I t ω m

/-- Definitional equality for `worPayoffDev`. -/
@[grind =]
lemma worPayoffDev_def {N : ℕ} {Ω : Type*} (pop : AuditPopulation N) (I : ℕ → Ω → Fin N)
    (q : ℕ → Ω → Fin N → ℝ) (m : ℝ) (t : ℕ) (ω : Ω) :
    worPayoffDev pop I q m t ω = worObs pop I q t ω - worRemMean pop I t ω m :=
  rfl

/-- `worPayoffDev pop I q m t ω` equals `worStepEst pop I q t ω - m`. -/
@[simp, grind =]
theorem worPayoffDev_eq_worStepEst_sub {N : ℕ} {Ω : Type*} (pop : AuditPopulation N)
    (I : ℕ → Ω → Fin N) (q : ℕ → Ω → Fin N → ℝ) (m : ℝ) (t : ℕ) (ω : Ω) :
    worPayoffDev pop I q m t ω = worStepEst pop I q t ω - m :=
  worObs_sub_worRemMean pop I q t ω m

/-- Under `IsSequentialWoRSampling`, `worPayoffDev pop I q m t` is `ℱ t`-strongly measurable for
`t ∈ Finset.Icc 1 N`. -/
theorem worPayoffDev_stronglyMeasurable {N : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} {pop : AuditPopulation N} {I : ℕ → Ω → Fin N}
    {q : ℕ → Ω → Fin N → ℝ} (hWoR : IsSequentialWoRSampling ℱ P I q) (m : ℝ) {t : ℕ}
    (ht : t ∈ Finset.Icc 1 N) :
    StronglyMeasurable[ℱ t] (worPayoffDev pop I q m t) := by
  have heq : worPayoffDev pop I q m t = fun ω ↦ worStepEst pop I q t ω - m :=
    funext fun ω ↦ worPayoffDev_eq_worStepEst_sub pop I q m t ω
  exact heq ▸ (worStepEst_stronglyMeasurable hWoR ht).sub stronglyMeasurable_const

/-- One-step logarithmic growth rate `D_t(m, λ) = log(1 + λ (Z_t - μ_t(m)))`. -/
def worOneStepGrowth {N : ℕ} {Ω : Type*} (pop : AuditPopulation N) (I : ℕ → Ω → Fin N)
    (q : ℕ → Ω → Fin N → ℝ) (m lam : ℝ) (t : ℕ) (ω : Ω) : ℝ :=
  oneStepGrowthRate (worPayoffDev pop I q m t ω) lam

/-- Definitional equality for `worOneStepGrowth`. -/
@[grind =]
lemma worOneStepGrowth_def {N : ℕ} {Ω : Type*} (pop : AuditPopulation N) (I : ℕ → Ω → Fin N)
    (q : ℕ → Ω → Fin N → ℝ) (m lam : ℝ) (t : ℕ) (ω : Ω) :
    worOneStepGrowth pop I q m lam t ω = oneStepGrowthRate (worPayoffDev pop I q m t ω) lam :=
  rfl

/-- Quadratic lower-bound surrogate `B_t(m, λ) = λ (Z_t - μ_t(m)) - λ^2 (Z_t - μ_t(m))^2`. -/
def worQuadGrowthBound {N : ℕ} {Ω : Type*} (pop : AuditPopulation N) (I : ℕ → Ω → Fin N)
    (q : ℕ → Ω → Fin N → ℝ) (m lam : ℝ) (t : ℕ) (ω : Ω) : ℝ :=
  quadGrowthBound (worPayoffDev pop I q m t ω) lam

/-- Definitional equality for `worQuadGrowthBound`. -/
@[grind =]
lemma worQuadGrowthBound_def {N : ℕ} {Ω : Type*} (pop : AuditPopulation N) (I : ℕ → Ω → Fin N)
    (q : ℕ → Ω → Fin N → ℝ) (m lam : ℝ) (t : ℕ) (ω : Ω) :
    worQuadGrowthBound pop I q m lam t ω = quadGrowthBound (worPayoffDev pop I q m t ω) lam :=
  rfl

/-- Whenever `|lam * worPayoffDev pop I q m t ω| ≤ 1 / 2`, `worQuadGrowthBound` lower-bounds
`worOneStepGrowth`. -/
theorem worQuadGrowthBound_le_worOneStepGrowth {N : ℕ} {Ω : Type*} (pop : AuditPopulation N)
    (I : ℕ → Ω → Fin N) (q : ℕ → Ω → Fin N → ℝ) {m lam : ℝ} {t : ℕ} {ω : Ω}
    (h : |lam * worPayoffDev pop I q m t ω| ≤ 1 / 2) :
    worQuadGrowthBound pop I q m lam t ω ≤ worOneStepGrowth pop I q m lam t ω :=
  quadGrowthBound_le_oneStepGrowthRate h

/-- Cumulative quadratic growth bound over `Finset.Icc 1 n`. -/
theorem sum_worQuadGrowthBound_eq {N : ℕ} {Ω : Type*} (pop : AuditPopulation N)
    (I : ℕ → Ω → Fin N) (q : ℕ → Ω → Fin N → ℝ) (m lam : ℝ) (n : ℕ) (ω : Ω) :
    (∑ t ∈ Finset.Icc 1 n, worQuadGrowthBound pop I q m lam t ω) =
      lam * (∑ t ∈ Finset.Icc 1 n, worPayoffDev pop I q m t ω) -
        lam ^ 2 * (∑ t ∈ Finset.Icc 1 n, (worPayoffDev pop I q m t ω) ^ 2) :=
  sum_quadGrowthBound_eq (fun t ↦ worPayoffDev pop I q m t ω) n lam

/-- Retrospective clamped Kelly bet `clampedKellyBet c A_n V_n` maximizes the cumulative
quadratic surrogate `∑ t ∈ [1, n], B_t(m, λ)` over `λ ∈ [-1/(2c), 1/(2c)]`. -/
theorem sum_worQuadGrowthBound_le_clampedKellyBet {N : ℕ} {Ω : Type*} (pop : AuditPopulation N)
    (I : ℕ → Ω → Fin N) (q : ℕ → Ω → Fin N → ℝ) {m c lam : ℝ} {n : ℕ} {ω : Ω} (hc : 0 < c)
    (hV : 0 < ∑ t ∈ Finset.Icc 1 n, (worPayoffDev pop I q m t ω) ^ 2)
    (hlam : lam ∈ Set.Icc (-1 / (2 * c)) (1 / (2 * c))) :
    (∑ t ∈ Finset.Icc 1 n, worQuadGrowthBound pop I q m lam t ω) ≤
      ∑ t ∈ Finset.Icc 1 n, worQuadGrowthBound pop I q m (clampedKellyBet c
        (∑ j ∈ Finset.Icc 1 n, worPayoffDev pop I q m j ω)
        (∑ j ∈ Finset.Icc 1 n, (worPayoffDev pop I q m j ω) ^ 2)) t ω := by
  rw [sum_worQuadGrowthBound_eq, sum_worQuadGrowthBound_eq]
  exact quad_obj_le_at_clampedKellyBet hc hV hlam

/-- Predictable empirical Kelly ratio `A_{t-1} / V_{t-1}` from past payoff deviations. -/
def worApproxKellyRatio {N : ℕ} {Ω : Type*} (pop : AuditPopulation N) (I : ℕ → Ω → Fin N)
    (q : ℕ → Ω → Fin N → ℝ) (m : ℝ) (t : ℕ) (ω : Ω) : ℝ :=
  approxKellyRatio (fun j ↦ worPayoffDev pop I q m j ω) t

/-- Definitional equality for `worApproxKellyRatio`. -/
@[grind =]
lemma worApproxKellyRatio_def {N : ℕ} {Ω : Type*} (pop : AuditPopulation N) (I : ℕ → Ω → Fin N)
    (q : ℕ → Ω → Fin N → ℝ) (m : ℝ) (t : ℕ) (ω : Ω) :
    worApproxKellyRatio pop I q m t ω = approxKellyRatio (fun j ↦ worPayoffDev pop I q m j ω) t :=
  rfl

/-- At step `t = 1`, `worApproxKellyRatio` vanishes. -/
@[simp, grind =]
lemma worApproxKellyRatio_one {N : ℕ} {Ω : Type*} (pop : AuditPopulation N) (I : ℕ → Ω → Fin N)
    (q : ℕ → Ω → Fin N → ℝ) (m : ℝ) (ω : Ω) :
    worApproxKellyRatio pop I q m 1 ω = 0 :=
  approxKellyRatio_one _

/-- Under `IsSequentialWoRSampling`, `worApproxKellyRatio pop I q m t` is `ℱ (t - 1)`-strongly
measurable for `t ∈ Finset.Icc 1 N`. -/
theorem stronglyMeasurable_worApproxKellyRatio {N : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} {pop : AuditPopulation N} {I : ℕ → Ω → Fin N}
    {q : ℕ → Ω → Fin N → ℝ} (hWoR : IsSequentialWoRSampling ℱ P I q) (m : ℝ) {t : ℕ}
    (ht : t ∈ Finset.Icc 1 N) :
    StronglyMeasurable[ℱ (t - 1)] (worApproxKellyRatio pop I q m t) := by
  have heq : worApproxKellyRatio pop I q m t =
      fun ω ↦ (∑ j ∈ Finset.Ico 1 t, worPayoffDev pop I q m j ω) /
        ∑ j ∈ Finset.Ico 1 t, (worPayoffDev pop I q m j ω) ^ 2 := rfl
  have hterm (j : ℕ) (hj : j ∈ Finset.Ico 1 t) :
      StronglyMeasurable[ℱ (t - 1)] (worPayoffDev pop I q m j) := by
    have hjN : j ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hj).1,
      (Nat.le_pred_of_lt (Finset.mem_Ico.mp hj).2).trans
        ((Nat.sub_le t 1).trans (Finset.mem_Icc.mp ht).2)⟩
    exact (worPayoffDev_stronglyMeasurable hWoR m hjN).mono
      (ℱ.mono (Nat.le_pred_of_lt (Finset.mem_Ico.mp hj).2))
  exact heq ▸ (Finset.stronglyMeasurable_fun_sum _ fun j hj ↦ hterm j hj).div
    (Finset.stronglyMeasurable_fun_sum _ fun j hj ↦ (hterm j hj).pow 2)

/-- Sequential `ApproxKelly` betting strategy `λ_t(m) = c_t * (A_{t-1} / V_{t-1})`. -/
def worApproxKellyBet {N : ℕ} {Ω : Type*} (pop : AuditPopulation N) (I : ℕ → Ω → Fin N)
    (q : ℕ → Ω → Fin N → ℝ) (c : ℕ → Ω → ℝ) (m : ℝ) (t : ℕ) (ω : Ω) : ℝ :=
  approxKellyBet (fun j ↦ c j ω) (fun j ↦ worPayoffDev pop I q m j ω) t

/-- Definitional equality for `worApproxKellyBet`. -/
@[grind =]
lemma worApproxKellyBet_def {N : ℕ} {Ω : Type*} (pop : AuditPopulation N) (I : ℕ → Ω → Fin N)
    (q : ℕ → Ω → Fin N → ℝ) (c : ℕ → Ω → ℝ) (m : ℝ) (t : ℕ) (ω : Ω) :
    worApproxKellyBet pop I q c m t ω = c t ω * worApproxKellyRatio pop I q m t ω :=
  rfl

/-- At step `t = 1`, `worApproxKellyBet` vanishes. -/
@[simp, grind =]
lemma worApproxKellyBet_one {N : ℕ} {Ω : Type*} (pop : AuditPopulation N) (I : ℕ → Ω → Fin N)
    (q : ℕ → Ω → Fin N → ℝ) (c : ℕ → Ω → ℝ) (m : ℝ) (ω : Ω) :
    worApproxKellyBet pop I q c m 1 ω = 0 := by
  simp [worApproxKellyBet_def]

/-- Predictable measurability of `worApproxKellyBet` when `c t` is `ℱ (t - 1)`-strongly
measurable. -/
theorem stronglyMeasurable_worApproxKellyBet {N : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} {pop : AuditPopulation N} {I : ℕ → Ω → Fin N}
    {q : ℕ → Ω → Fin N → ℝ} {c : ℕ → Ω → ℝ} (hWoR : IsSequentialWoRSampling ℱ P I q) (m : ℝ)
    {t : ℕ} (ht : t ∈ Finset.Icc 1 N) (hc : StronglyMeasurable[ℱ (t - 1)] (c t)) :
    StronglyMeasurable[ℱ (t - 1)] (worApproxKellyBet pop I q c m t) :=
  hc.mul (stronglyMeasurable_worApproxKellyRatio hWoR m ht)

/-- Canonical predictable nonnegative rescaling `c_t` bounding `|λ_t(m) (Z_t - μ_t(m))| ≤ 1 / 2`
everywhere. -/
def safeApproxKellyScale {N : ℕ} {Ω : Type*} (pop : AuditPopulation N) (I : ℕ → Ω → Fin N)
    (q : ℕ → Ω → Fin N → ℝ) (m : ℝ) (t : ℕ) (ω : Ω) : ℝ :=
  1 / (2 * max 1 (|worApproxKellyRatio pop I q m t ω| *
    ∑ i : Fin N, |stepObs pop.weight pop.f (q t ω) i - worRemMean pop I t ω m|))

/-- Definitional equality for `safeApproxKellyScale`. -/
@[grind =]
lemma safeApproxKellyScale_def {N : ℕ} {Ω : Type*} (pop : AuditPopulation N) (I : ℕ → Ω → Fin N)
    (q : ℕ → Ω → Fin N → ℝ) (m : ℝ) (t : ℕ) (ω : Ω) :
    safeApproxKellyScale pop I q m t ω =
      1 / (2 * max 1 (|worApproxKellyRatio pop I q m t ω| *
        ∑ i : Fin N, |stepObs pop.weight pop.f (q t ω) i - worRemMean pop I t ω m|)) :=
  rfl

/-- `safeApproxKellyScale` is strictly positive everywhere. -/
theorem safeApproxKellyScale_pos {N : ℕ} {Ω : Type*} (pop : AuditPopulation N)
    (I : ℕ → Ω → Fin N) (q : ℕ → Ω → Fin N → ℝ) (m : ℝ) (t : ℕ) (ω : Ω) :
    0 < safeApproxKellyScale pop I q m t ω :=
  div_pos zero_lt_one (mul_pos zero_lt_two (lt_of_lt_of_le zero_lt_one (le_max_left _ _)))

/-- Under `IsSequentialWoRSampling`, `safeApproxKellyScale pop I q m t` is `ℱ (t - 1)`-strongly
measurable for `t ∈ Finset.Icc 1 N`. -/
theorem stronglyMeasurable_safeApproxKellyScale {N : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} {pop : AuditPopulation N} {I : ℕ → Ω → Fin N}
    {q : ℕ → Ω → Fin N → ℝ} (hWoR : IsSequentialWoRSampling ℱ P I q) (m : ℝ) {t : ℕ}
    (ht : t ∈ Finset.Icc 1 N) :
    StronglyMeasurable[ℱ (t - 1)] (safeApproxKellyScale pop I q m t) := by
  have hr := stronglyMeasurable_worApproxKellyRatio (pop := pop) hWoR m ht
  have hrem := worRemMean_stronglyMeasurable (pop := pop) hWoR ht m
  have hsum : StronglyMeasurable[ℱ (t - 1)]
      (fun ω ↦ ∑ i : Fin N, |stepObs pop.weight pop.f (q t ω) i - worRemMean pop I t ω m|) :=
    Finset.stronglyMeasurable_fun_sum _ fun i _ ↦ continuous_abs.comp_stronglyMeasurable
      ((stronglyMeasurable_const.mul (stronglyMeasurable_const.div ((hWoR t ht).2.1 i))).sub hrem)
  have hmax : StronglyMeasurable[ℱ (t - 1)]
      (fun ω ↦ max (1 : ℝ) (|worApproxKellyRatio pop I q m t ω| *
        ∑ i : Fin N, |stepObs pop.weight pop.f (q t ω) i - worRemMean pop I t ω m|)) :=
    (measurable_const.max
      ((continuous_abs.comp_stronglyMeasurable hr).mul hsum).measurable).stronglyMeasurable
  exact stronglyMeasurable_const.div (stronglyMeasurable_const.mul hmax)

/-- Safely rescaled predictable `ApproxKelly` bet using `safeApproxKellyScale`. -/
def safeApproxKellyBet {N : ℕ} {Ω : Type*} (pop : AuditPopulation N) (I : ℕ → Ω → Fin N)
    (q : ℕ → Ω → Fin N → ℝ) (m : ℝ) (t : ℕ) (ω : Ω) : ℝ :=
  worApproxKellyBet pop I q (safeApproxKellyScale pop I q m) m t ω

/-- Definitional equality for `safeApproxKellyBet`. -/
@[grind =]
lemma safeApproxKellyBet_def {N : ℕ} {Ω : Type*} (pop : AuditPopulation N) (I : ℕ → Ω → Fin N)
    (q : ℕ → Ω → Fin N → ℝ) (m : ℝ) (t : ℕ) (ω : Ω) :
    safeApproxKellyBet pop I q m t ω =
      safeApproxKellyScale pop I q m t ω * worApproxKellyRatio pop I q m t ω :=
  rfl

/-- At step `t = 1`, `safeApproxKellyBet` vanishes. -/
@[simp, grind =]
lemma safeApproxKellyBet_one {N : ℕ} {Ω : Type*} (pop : AuditPopulation N) (I : ℕ → Ω → Fin N)
    (q : ℕ → Ω → Fin N → ℝ) (m : ℝ) (ω : Ω) :
    safeApproxKellyBet pop I q m 1 ω = 0 :=
  worApproxKellyBet_one _ _ _ _ _ _

/-- Under `IsSequentialWoRSampling`, `safeApproxKellyBet pop I q m t` is `ℱ (t - 1)`-strongly
measurable for `t ∈ Finset.Icc 1 N`. -/
theorem stronglyMeasurable_safeApproxKellyBet {N : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} {pop : AuditPopulation N} {I : ℕ → Ω → Fin N}
    {q : ℕ → Ω → Fin N → ℝ} (hWoR : IsSequentialWoRSampling ℱ P I q) (m : ℝ) {t : ℕ}
    (ht : t ∈ Finset.Icc 1 N) :
    StronglyMeasurable[ℱ (t - 1)] (safeApproxKellyBet pop I q m t) :=
  stronglyMeasurable_worApproxKellyBet hWoR m ht
    (stronglyMeasurable_safeApproxKellyScale hWoR m ht)

/-- Everywhere quadratic-validity bound: `|safeApproxKellyBet * worPayoffDev| ≤ 1 / 2`. -/
theorem abs_safeApproxKellyBet_mul_worPayoffDev_le_half {N : ℕ} {Ω : Type*}
    (pop : AuditPopulation N) (I : ℕ → Ω → Fin N) (q : ℕ → Ω → Fin N → ℝ) (m : ℝ) (t : ℕ)
    (ω : Ω) :
    |safeApproxKellyBet pop I q m t ω * worPayoffDev pop I q m t ω| ≤ 1 / 2 := by
  let S : ℝ := ∑ i : Fin N, |stepObs pop.weight pop.f (q t ω) i - worRemMean pop I t ω m|
  let R : ℝ := |worApproxKellyRatio pop I q m t ω|
  have hdev : |worPayoffDev pop I q m t ω| ≤ S := by
    rw [worPayoffDev_def, worObs_def]
    exact Finset.single_le_sum (f := fun i ↦ |stepObs pop.weight pop.f (q t ω) i -
      worRemMean pop I t ω m|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ (I t ω))
  have hc_nn : 0 ≤ safeApproxKellyScale pop I q m t ω :=
    (safeApproxKellyScale_pos pop I q m t ω).le
  have hmax_pos : 0 < max 1 (R * S) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  calc |safeApproxKellyBet pop I q m t ω * worPayoffDev pop I q m t ω|
      = safeApproxKellyScale pop I q m t ω * (R * |worPayoffDev pop I q m t ω|) := by
        rw [safeApproxKellyBet_def, mul_assoc, abs_mul, abs_of_nonneg hc_nn, abs_mul]
    _ ≤ safeApproxKellyScale pop I q m t ω * (R * S) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdev (abs_nonneg _)) hc_nn
    _ ≤ safeApproxKellyScale pop I q m t ω * max 1 (R * S) :=
        mul_le_mul_of_nonneg_left (le_max_right _ _) hc_nn
    _ = 1 / 2 := by
        rw [safeApproxKellyScale_def]
        change 1 / (2 * max 1 (R * S)) * max 1 (R * S) = 1 / 2
        field_simp [hmax_pos.ne']

/-- Everywhere strict positivity of the one-step wealth multiplier under `safeApproxKellyBet`. -/
theorem one_add_safeApproxKellyBet_mul_pos {N : ℕ} {Ω : Type*} (pop : AuditPopulation N)
    (I : ℕ → Ω → Fin N) (q : ℕ → Ω → Fin N → ℝ) (m : ℝ) (t : ℕ) (ω : Ω) :
    0 < 1 + safeApproxKellyBet pop I q m t ω *
      (worObs pop I q t ω - worRemMean pop I t ω m) := by
  have h := abs_safeApproxKellyBet_mul_worPayoffDev_le_half pop I q m t ω
  rw [abs_le, worPayoffDev_def] at h
  linarith [h.1]

/-- Everywhere quadratic lower bound on the one-step growth rate for `safeApproxKellyBet`. -/
theorem worQuadGrowthBound_le_worOneStepGrowth_safeApproxKelly {N : ℕ} {Ω : Type*}
    (pop : AuditPopulation N) (I : ℕ → Ω → Fin N) (q : ℕ → Ω → Fin N → ℝ) (m : ℝ) (t : ℕ)
    (ω : Ω) :
    worQuadGrowthBound pop I q m (safeApproxKellyBet pop I q m t ω) t ω ≤
      worOneStepGrowth pop I q m (safeApproxKellyBet pop I q m t ω) t ω :=
  worQuadGrowthBound_le_worOneStepGrowth pop I q
    (abs_safeApproxKellyBet_mul_worPayoffDev_le_half pop I q m t ω)

/-- **Test martingale theorem for `safeApproxKellyBet`**. -/
theorem isTestMartingale_safeApproxKelly {N : ℕ} [NeZero N] {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {pop : AuditPopulation N} {I : ℕ → Ω → Fin N} {q : ℕ → Ω → Fin N → ℝ}
    (hWoR : IsSequentialWoRSampling ℱ P I q)
    (hsupp : ∀ t ∈ Finset.Icc 1 N,
      ∀ᵐ ω ∂P, ∀ i ∈ remainingIndices I t ω, pop.weight i * pop.f i ≠ 0 → q t ω i ≠ 0) :
    IsTestMartingale (worWealth pop I q (safeApproxKellyBet pop I q pop.mStar) pop.mStar) ℱ P :=
  isTestMartingale_worWealth hWoR hsupp
    (fun _ ht ↦ stronglyMeasurable_safeApproxKellyBet hWoR pop.mStar ht)
    (fun t _ ↦ Eventually.of_forall fun ω ↦
      (one_add_safeApproxKellyBet_mul_pos pop I q pop.mStar t ω).le)

private lemma propMSupport_of_worSpace {N : ℕ} [NeZero N] (pop : AuditPopulation N)
    {t : ℕ} (ht : t ∈ Finset.Icc 1 N) (ω : WoRSpace N)
    {i : Fin N} (hi : i ∈ remainingIndices (worSpaceIndex N) t ω) :
    worSpaceStrategy N (propMAdaptiveRule pop) t ω i ≠ 0 := by
  have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
  have htN : t ≤ N := (Finset.mem_Icc.mp ht).2
  have himg : remainingIndices (worSpaceIndex N) t ω =
      Finset.univ \ Finset.univ.image (worSpacePrefix N (t - 1) ω) := by
    rw [remainingIndices_def]; congr 1; ext x
    simp only [Finset.mem_image, Finset.mem_Ico, Finset.mem_univ, true_and, worSpacePrefix_def]
    exact ⟨fun ⟨j, hj, hji⟩ ↦ ⟨⟨j - 1, by omega⟩, by simp [show j - 1 + 1 = j by omega, hji]⟩,
      fun ⟨j, hji⟩ ↦ ⟨j.1 + 1, ⟨Nat.succ_pos _, by omega⟩, hji⟩⟩
  change propMDist (Finset.univ \ Finset.univ.image (worSpacePrefix N (t - 1) ω))
    pop.weight i ≠ 0
  rw [propMDist_of_mem _ (himg ▸ hi)]
  have hsum : 0 < ∑ j ∈ Finset.univ \ Finset.univ.image (worSpacePrefix N (t - 1) ω),
      pop.weight j := Finset.sum_pos (fun j _ ↦ txWeight_pos pop.m_pos j) ⟨i, himg ▸ hi⟩
  exact div_ne_zero (txWeight_pos pop.m_pos i).ne' hsum.ne'

local instance instIsProbabilityMeasure_benchmarkPropMMeasure :
    IsProbabilityMeasure benchmarkPropMMeasure :=
  show IsProbabilityMeasure (worSpaceMeasure _ _) from inferInstance

/-- **Concrete `ApproxKelly` betting CS witness** on `(WoRSpace 3, benchmarkPropMMeasure,
benchmarkAuditPop3)` together with rejection of `m = 0` at `δ = 4 / 5`. -/
theorem benchmarkPropM_bettingCS_isAuditConfidenceSeq {δ : ℝ} (hδ : 0 < δ) :
    let pop := benchmarkAuditPop3
    let I := worSpaceIndex 3
    let q := worSpaceStrategy 3 (propMAdaptiveRule pop)
    let bet := safeApproxKellyBet pop I q
    IsAuditConfidenceSeq (worSpaceFiltration 3) benchmarkPropMMeasure 3
      (bettingCS pop I q bet δ) pop.mStar δ ∧
      ∃ ω : WoRSpace 3,
        0 ∉ bettingCS pop I q (safeApproxKellyBet pop I q) (4 / 5) 3 ω := by
  dsimp only
  let pop := benchmarkAuditPop3
  let I := worSpaceIndex 3
  let q := worSpaceStrategy 3 (propMAdaptiveRule pop)
  let bet := safeApproxKellyBet pop I q
  refine ⟨bettingCS_isAuditConfidenceSeq isSequentialWoRSampling_benchmarkPropMMeasure
    (fun _ ht ↦ Eventually.of_forall fun ω _ hi _ ↦ propMSupport_of_worSpace pop ht ω hi)
    (fun _ ht ↦ stronglyMeasurable_safeApproxKellyBet
      isSequentialWoRSampling_benchmarkPropMMeasure pop.mStar ht)
    (fun t _ ↦ Eventually.of_forall fun ω ↦
      (one_add_safeApproxKellyBet_mul_pos pop I q pop.mStar t ω).le) hδ, ?_⟩
  let ω₀ : WoRSpace 3 := ⟨![2, 1, 0], fun a b h ↦ by fin_cases a <;> fin_cases b <;> simp_all⟩
  refine ⟨ω₀, fun hmem ↦ ?_⟩
  have hlt := (mem_bettingCS_iff.mp hmem).2
  have hw_eval (i : Fin 3) : pop.weight i = ![1 / 10, 3 / 10, 3 / 5] i := by
    rw [AuditPopulation.weight_def]
    change txWeight ![100, 300, 600] i = _
    fin_cases i <;>
      simp [txWeight_def, totalMonetaryValue_def, Fin.sum_univ_three] <;> norm_num
  have hf_eval (i : Fin 3) : pop.f i = ![1 / 10, 1 / 2, 4 / 5] i := by
    fin_cases i <;> rfl
  have hI1 : I 1 ω₀ = 2 := rfl
  have hI2 : I 2 ω₀ = 1 := rfl
  have hI3 : I 3 ω₀ = 0 := rfl
  have hq1_eval (i : Fin 3) : q 1 ω₀ i = ![1 / 10, 3 / 10, 3 / 5] i := by
    have h0 : (Finset.univ : Finset (Fin 3)) \ Finset.univ.image (worSpacePrefix 3 0 ω₀) =
        Finset.univ := by ext x; simp
    change propMDist (Finset.univ \ Finset.univ.image (worSpacePrefix 3 0 ω₀)) pop.weight i = _
    rw [h0]; fin_cases i <;> simp [Fin.sum_univ_three, hw_eval] <;> norm_num
  have hq2_eval (i : Fin 3) : q 2 ω₀ i = ![1 / 4, 3 / 4, 0] i := by
    have h1 : (Finset.univ : Finset (Fin 3)) \ Finset.univ.image (worSpacePrefix 3 1 ω₀) =
        {0, 1} := by ext x; fin_cases x <;> simp [worSpacePrefix_def, ω₀]
    change propMDist (Finset.univ \ Finset.univ.image (worSpacePrefix 3 1 ω₀)) pop.weight i = _
    rw [h1]; fin_cases i <;> simp [hw_eval] <;> norm_num
  have hq3_eval (i : Fin 3) : q 3 ω₀ i = ![1, 0, 0] i := by
    have h2 : (Finset.univ : Finset (Fin 3)) \ Finset.univ.image (worSpacePrefix 3 2 ω₀) =
        {0} := by ext x; fin_cases x <;> simp [worSpacePrefix_def, ω₀]
    change propMDist (Finset.univ \ Finset.univ.image (worSpacePrefix 3 2 ω₀)) pop.weight i = _
    rw [h2]; fin_cases i <;> simp [hw_eval]
  have hs1 (i : Fin 3) : stepObs pop.weight pop.f (q 1 ω₀) i = ![1 / 10, 1 / 2, 4 / 5] i := by
    fin_cases i <;> simp [stepObs_def, hq1_eval, hw_eval, hf_eval]
  have hs2 (i : Fin 3) : stepObs pop.weight pop.f (q 2 ω₀) i = ![1 / 25, 1 / 5, 0] i := by
    fin_cases i <;> simp [stepObs_def, hq2_eval, hw_eval, hf_eval] <;> norm_num
  have hs3 (i : Fin 3) : stepObs pop.weight pop.f (q 3 ω₀) i = ![1 / 100, 0, 0] i := by
    fin_cases i <;> simp [stepObs_def, hq3_eval, hw_eval, hf_eval]; norm_num
  have hm1 : worRemMean pop I 1 ω₀ 0 = 0 := by simp [worRemMean_def]
  have hm2 : worRemMean pop I 2 ω₀ 0 = -12 / 25 := by
    have hico : Finset.Ico 1 2 = {1} := by decide
    simp [worRemMean_def, hico, hI1, hw_eval, hf_eval]; norm_num
  have hm3 : worRemMean pop I 3 ω₀ 0 = -63 / 100 := by
    have hico : Finset.Ico 1 3 = {1, 2} := by decide
    rw [worRemMean_def, hico, Finset.sum_insert (by decide), Finset.sum_singleton]
    simp [hI1, hI2, hw_eval, hf_eval]; norm_num
  have hd1 : worPayoffDev pop I q 0 1 ω₀ = 4 / 5 := by
    rw [worPayoffDev_def, worObs_def, hI1, hs1, hm1]; norm_num
  have hd2 : worPayoffDev pop I q 0 2 ω₀ = 17 / 25 := by
    rw [worPayoffDev_def, worObs_def, hI2, hs2, hm2]; norm_num
  have hd3 : worPayoffDev pop I q 0 3 ω₀ = 16 / 25 := by
    rw [worPayoffDev_def, worObs_def, hI3, hs3, hm3]; norm_num
  have hb1 : bet 0 1 ω₀ = 0 := safeApproxKellyBet_one _ _ _ _ _
  have hb2 : bet 0 2 ω₀ = 25 / 84 := by
    have hico : Finset.Ico 1 2 = {1} := by decide
    have hsum2 : (∑ i : Fin 3,
        |stepObs pop.weight pop.f (q 2 ω₀) i - worRemMean pop I 2 ω₀ 0|) = 42 / 25 := by
      simp [Fin.sum_univ_three, hs2, hm2]; norm_num
    rw [show bet 0 2 ω₀ = safeApproxKellyBet pop I q 0 2 ω₀ from rfl, safeApproxKellyBet_def,
      safeApproxKellyScale_def, worApproxKellyRatio_def, approxKellyRatio_def, hsum2, hico,
      Finset.sum_singleton, Finset.sum_singleton, hd1]
    norm_num
  have hb3 : bet 0 3 ω₀ = 5 / 19 := by
    have hico : Finset.Ico 1 3 = {1, 2} := by decide
    have hsum3 : (∑ i : Fin 3,
        |stepObs pop.weight pop.f (q 3 ω₀) i - worRemMean pop I 3 ω₀ 0|) = 19 / 10 := by
      simp [Fin.sum_univ_three, hs3, hm3]; norm_num
    rw [show bet 0 3 ω₀ = safeApproxKellyBet pop I q 0 3 ω₀ from rfl, safeApproxKellyBet_def,
      safeApproxKellyScale_def, worApproxKellyRatio_def, approxKellyRatio_def, hsum3, hico,
      Finset.sum_insert (by decide), Finset.sum_singleton,
      Finset.sum_insert (by decide), Finset.sum_singleton, hd1, hd2]
    norm_num
  have hw : worWealth pop I q (bet 0) 0 3 ω₀ =
      (1 + bet 0 1 ω₀ * worPayoffDev pop I q 0 1 ω₀) *
        (1 + bet 0 2 ω₀ * worPayoffDev pop I q 0 2 ω₀) *
        (1 + bet 0 3 ω₀ * worPayoffDev pop I q 0 3 ω₀) := by
    rw [worWealth_eq_prod _ _ _ _ _ le_rfl]
    have h3 : Finset.Icc 1 3 = {1, 2, 3} := by decide
    rw [h3, Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    simp only [worPayoffDev_def]; ring
  rw [hw, hb1, hb2, hb3, hd1, hd2, hd3] at hlt
  norm_num at hlt

/-! ### 5. Section 2.2: Logical confidence sequence and combined CS -/

/-- Deterministic logical lower bound `L_ℓ(t) = ∑ j ∈ [1, t], π(I_j) f(I_j)` for `m*`. -/
def logicalLower {N : ℕ} {Ω : Type*} (pop : AuditPopulation N) (I : ℕ → Ω → Fin N)
    (t : ℕ) (ω : Ω) : ℝ :=
  ∑ j ∈ Finset.Icc 1 t, pop.weight (I j ω) * pop.f (I j ω)

/-- Definitional equality for `logicalLower`. -/
@[grind =]
lemma logicalLower_def {N : ℕ} {Ω : Type*} (pop : AuditPopulation N) (I : ℕ → Ω → Fin N)
    (t : ℕ) (ω : Ω) :
    logicalLower pop I t ω = ∑ j ∈ Finset.Icc 1 t, pop.weight (I j ω) * pop.f (I j ω) :=
  rfl

/-- At `t = 0`, `logicalLower` equals `0`. -/
@[simp, grind =]
lemma logicalLower_zero {N : ℕ} {Ω : Type*} (pop : AuditPopulation N) (I : ℕ → Ω → Fin N)
    (ω : Ω) :
    logicalLower pop I 0 ω = 0 := by
  simp [logicalLower]

/-- `logicalLower` is monotone in `t` whenever `[NeZero N]`. -/
theorem logicalLower_mono {N : ℕ} [NeZero N] {Ω : Type*} (pop : AuditPopulation N)
    (I : ℕ → Ω → Fin N) (ω : Ω) :
    Monotone (fun t ↦ logicalLower pop I t ω) := fun _ _ hst ↦
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hst)
    fun _ _ _ ↦ mul_nonneg (pop.isWeightDist.nonneg _) (pop.f_mem _).1

/-- Deterministic logical upper bound `U_ℓ(t) = L_ℓ(t) + ∑ i ∈ 𝒩_{t+1}, π(i)` for `m*`. -/
def logicalUpper {N : ℕ} {Ω : Type*} (pop : AuditPopulation N) (I : ℕ → Ω → Fin N)
    (t : ℕ) (ω : Ω) : ℝ :=
  logicalLower pop I t ω + ∑ i ∈ remainingIndices I (t + 1) ω, pop.weight i

/-- Definitional equality for `logicalUpper`. -/
@[grind =]
lemma logicalUpper_def {N : ℕ} {Ω : Type*} (pop : AuditPopulation N) (I : ℕ → Ω → Fin N)
    (t : ℕ) (ω : Ω) :
    logicalUpper pop I t ω =
      logicalLower pop I t ω + ∑ i ∈ remainingIndices I (t + 1) ω, pop.weight i :=
  rfl

/-- At `t = 0`, `logicalUpper` equals `1` whenever `[NeZero N]`. -/
@[simp, grind =]
lemma logicalUpper_zero {N : ℕ} [NeZero N] {Ω : Type*} (pop : AuditPopulation N)
    (I : ℕ → Ω → Fin N) (ω : Ω) :
    logicalUpper pop I 0 ω = 1 := by
  simp [logicalUpper_def, pop.isWeightDist.sum_eq_one]

/-- `logicalLower pop I t ω ≤ logicalUpper pop I t ω` everywhere when `[NeZero N]`. -/
theorem logicalLower_le_logicalUpper {N : ℕ} [NeZero N] {Ω : Type*} (pop : AuditPopulation N)
    (I : ℕ → Ω → Fin N) (t : ℕ) (ω : Ω) :
    logicalLower pop I t ω ≤ logicalUpper pop I t ω := by
  rw [logicalUpper_def, le_add_iff_nonneg_right]
  exact Finset.sum_nonneg fun i _ ↦ pop.isWeightDist.nonneg i

/-- Decomposition of `m*` into queried contributions up to step `t` and unqueried contributions in
`remainingIndices I (t + 1) ω`. -/
theorem mStar_eq_logicalLower_add_remaining {N : ℕ} {Ω : Type*} (pop : AuditPopulation N)
    (I : ℕ → Ω → Fin N) {t : ℕ} {ω : Ω}
    (hinj : ∀ j₁ ∈ Finset.Icc 1 t, ∀ j₂ ∈ Finset.Icc 1 t, j₁ ≠ j₂ → I j₁ ω ≠ I j₂ ω) :
    pop.mStar = logicalLower pop I t ω +
      ∑ i ∈ remainingIndices I (t + 1) ω, pop.weight i * pop.f i := by
  rw [AuditPopulation.mStar_def, trueMisstatedFrac_def, logicalLower_def, remainingIndices_def]
  have hIco : Finset.Ico 1 (t + 1) = Finset.Icc 1 t := by
    ext j; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
  have hsplit : ∑ i : Fin N, pop.weight i * pop.f i =
      (∑ i ∈ (Finset.Icc 1 t).image (fun j ↦ I j ω), pop.weight i * pop.f i) +
        ∑ i ∈ Finset.univ \ (Finset.Icc 1 t).image (fun j ↦ I j ω),
          pop.weight i * pop.f i := by
    rw [add_comm]
    exact (Finset.sum_sdiff (Finset.subset_univ ((Finset.Icc 1 t).image (fun j ↦ I j ω)))).symm
  have himg : ∑ i ∈ (Finset.Icc 1 t).image (fun j ↦ I j ω), pop.weight i * pop.f i =
      ∑ j ∈ Finset.Icc 1 t, pop.weight (I j ω) * pop.f (I j ω) :=
    Finset.sum_image fun j₁ hj₁ j₂ hj₂ heq ↦ by_contra fun hne ↦ hinj j₁ hj₁ j₂ hj₂ hne heq
  rw [hIco]; linarith

/-- Deterministic logical confidence sequence `C_ℓ(t) = [L_ℓ(t), U_ℓ(t)]`. -/
def logicalCS {N : ℕ} {Ω : Type*} (pop : AuditPopulation N) (I : ℕ → Ω → Fin N)
    (t : ℕ) (ω : Ω) : Set ℝ :=
  Set.Icc (logicalLower pop I t ω) (logicalUpper pop I t ω)

/-- Definitional equality for `logicalCS`. -/
lemma logicalCS_def {N : ℕ} {Ω : Type*} (pop : AuditPopulation N) (I : ℕ → Ω → Fin N)
    (t : ℕ) (ω : Ω) :
    logicalCS pop I t ω = Set.Icc (logicalLower pop I t ω) (logicalUpper pop I t ω) :=
  rfl

/-- Membership characterization for `logicalCS`. -/
@[simp, grind =]
lemma mem_logicalCS_iff {N : ℕ} {Ω : Type*} {pop : AuditPopulation N} {I : ℕ → Ω → Fin N}
    {t : ℕ} {ω : Ω} {m : ℝ} :
    m ∈ logicalCS pop I t ω ↔ logicalLower pop I t ω ≤ m ∧ m ≤ logicalUpper pop I t ω :=
  Iff.rfl

/-- Whenever `{I 1 ω, ..., I t ω}` are pairwise distinct, `pop.mStar ∈ logicalCS pop I t ω`. -/
theorem mStar_mem_logicalCS_of_pairwise_ne {N : ℕ} [NeZero N] {Ω : Type*}
    (pop : AuditPopulation N) (I : ℕ → Ω → Fin N) {t : ℕ} {ω : Ω}
    (hinj : ∀ j₁ ∈ Finset.Icc 1 t, ∀ j₂ ∈ Finset.Icc 1 t, j₁ ≠ j₂ → I j₁ ω ≠ I j₂ ω) :
    pop.mStar ∈ logicalCS pop I t ω := by
  rw [mem_logicalCS_iff, mStar_eq_logicalLower_add_remaining pop I hinj, logicalUpper_def]
  exact ⟨le_add_of_nonneg_right
      (Finset.sum_nonneg fun i _ ↦ mul_nonneg (pop.isWeightDist.nonneg i) (pop.f_mem i).1),
    add_le_add_right (Finset.sum_le_sum fun i _ ↦
      (mul_le_mul_of_nonneg_left (pop.f_mem i).2 (pop.isWeightDist.nonneg i)).trans_eq
        (mul_one _)) _⟩

/-- Exact width formula for `logicalCS`:
`setWidth (logicalCS pop I t ω) = ∑ i ∈ remainingIndices I (t + 1) ω, pop.weight i`. -/
theorem setWidth_logicalCS {N : ℕ} [NeZero N] {Ω : Type*} (pop : AuditPopulation N)
    (I : ℕ → Ω → Fin N) (t : ℕ) (ω : Ω) :
    setWidth (logicalCS pop I t ω) = ∑ i ∈ remainingIndices I (t + 1) ω, pop.weight i := by
  rw [logicalCS_def, setWidth_Icc (logicalLower_le_logicalUpper pop I t ω), logicalUpper_def]
  ring

section LogicalAndCombinedCS

variable {N : ℕ} [NeZero N] {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ}
  {P : Measure Ω} {pop : AuditPopulation N} {I : ℕ → Ω → Fin N} {q : ℕ → Ω → Fin N → ℝ}

omit [NeZero N] in
private lemma logicalLower_stronglyMeasurable (hWoR : IsSequentialWoRSampling ℱ P I q)
    {t : ℕ} (ht : t ∈ Finset.Icc 1 N) :
    StronglyMeasurable[ℱ t] (logicalLower pop I t) := by
  refine Finset.stronglyMeasurable_fun_sum _ fun j hj ↦ ?_
  have hjN : j ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1,
    (Finset.mem_Icc.mp hj).2.trans (Finset.mem_Icc.mp ht).2⟩
  have hIj : Measurable[ℱ t] (I j) := (hWoR j hjN).1.mono (ℱ.mono (Finset.mem_Icc.mp hj).2) le_rfl
  exact (Measurable.comp (measurable_of_finite (fun x : Fin N ↦ pop.weight x * pop.f x))
    hIj).stronglyMeasurable

omit [NeZero N] in
private lemma logicalUpper_stronglyMeasurable (hWoR : IsSequentialWoRSampling ℱ P I q)
    {t : ℕ} (ht : t ∈ Finset.Icc 1 N) :
    StronglyMeasurable[ℱ t] (logicalUpper pop I t) := by
  have hrem_eq : (fun ω ↦ ∑ i ∈ remainingIndices I (t + 1) ω, pop.weight i) =
      fun ω ↦ ∑ i : Fin N, if i ∈ remainingIndices I (t + 1) ω then pop.weight i else 0 := by
    ext ω; rw [← Finset.sum_filter]; congr 1; ext i; simp
  have hrem_m : StronglyMeasurable[ℱ t]
      (fun ω ↦ ∑ i ∈ remainingIndices I (t + 1) ω, pop.weight i) := by
    rw [hrem_eq]
    refine Finset.stronglyMeasurable_fun_sum _ fun i _ ↦ ?_
    have hnot : {ω | i ∉ remainingIndices I (t + 1) ω} =
        ⋃ j ∈ Finset.Icc 1 t, {ω | I j ω = i} := by
      ext ω
      simp only [mem_ofPred_eq, mem_remainingIndices_iff, Finset.mem_Ico, Set.mem_iUnion,
        Finset.mem_Icc, not_forall, not_not, exists_prop]
      exact ⟨fun ⟨j, hj, hji⟩ ↦ ⟨j, ⟨hj.1, Nat.lt_succ_iff.mp hj.2⟩, hji⟩,
        fun ⟨j, hj, hji⟩ ↦ ⟨j, ⟨hj.1, Nat.lt_succ_of_le hj.2⟩, hji⟩⟩
    have hmeas_not : MeasurableSet[ℱ t] {ω | i ∉ remainingIndices I (t + 1) ω} := by
      refine hnot ▸ Finset.measurableSet_biUnion _ fun j hj ↦ ?_
      have hjN : j ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1,
        (Finset.mem_Icc.mp hj).2.trans (Finset.mem_Icc.mp ht).2⟩
      exact ℱ.mono (Finset.mem_Icc.mp hj).2 _ ((hWoR j hjN).1 (MeasurableSet.singleton i))
    have hmeas_mem : MeasurableSet[ℱ t] {ω | i ∈ remainingIndices I (t + 1) ω} := by
      simpa only [Set.compl_ofPred, not_not] using hmeas_not.compl
    exact Measurable.stronglyMeasurable (measurable_const.piecewise hmeas_mem measurable_const)
  exact (logicalLower_stronglyMeasurable (pop := pop) hWoR ht).add hrem_m

/-- **Zero-error confidence sequence validity of `logicalCS`**: under `IsSequentialWoRSampling`,
`logicalCS pop I` is an `IsAuditConfidenceSeq` for `pop.mStar` at miscoverage level `δ = 0`. -/
theorem logicalCS_isAuditConfidenceSeq [IsProbabilityMeasure P]
    (hWoR : IsSequentialWoRSampling ℱ P I q) :
    IsAuditConfidenceSeq ℱ P N (logicalCS pop I) pop.mStar 0 := by
  refine ⟨fun t ht ↦ ?_, ?_⟩
  · have hset : {ω | pop.mStar ∈ logicalCS pop I t ω} =
        {ω | logicalLower pop I t ω ≤ pop.mStar} ∩
          {ω | pop.mStar ≤ logicalUpper pop I t ω} := by ext ω; simp
    exact hset ▸ (measurableSet_le (logicalLower_stronglyMeasurable hWoR ht).measurable
      measurable_const).inter
      (measurableSet_le measurable_const (logicalUpper_stronglyMeasurable hWoR ht).measurable)
  · have hae : ∀ᵐ ω ∂P, ∀ t ∈ Finset.Icc 1 N, pop.mStar ∈ logicalCS pop I t ω := by
      filter_upwards [hWoR.ae_pairwise_ne] with ω hpw t ht
      refine mStar_mem_logicalCS_of_pairwise_ne pop I fun j₁ hj₁ j₂ hj₂ hne ↦ ?_
      have htN : t ≤ N := (Finset.mem_Icc.mp ht).2
      exact hpw j₁ (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj₁).1,
        (Finset.mem_Icc.mp hj₁).2.trans htN⟩)
        j₂ (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj₂).1,
        (Finset.mem_Icc.mp hj₂).2.trans htN⟩) hne
    have hset : {ω | ∃ t ∈ Finset.Icc 1 N, pop.mStar ∉ logicalCS pop I t ω} =
        {ω | ¬ ∀ t ∈ Finset.Icc 1 N, pop.mStar ∈ logicalCS pop I t ω} := by
      ext ω; simp [and_assoc]
    rw [measureReal_def, hset, ae_iff.mp hae, ENNReal.toReal_zero]

end LogicalAndCombinedCS

/-- Running-intersection combined confidence sequence:
`\widetilde{C}_0 = [0, 1]` and `\widetilde{C}_t = C_t ∩ [L_ℓ(t), U_ℓ(t)] ∩ \widetilde{C}_{t-1}`.
-/
def combinedCS {N : ℕ} {Ω : Type*} (pop : AuditPopulation N) (I : ℕ → Ω → Fin N)
    (q : ℕ → Ω → Fin N → ℝ) (bet : ℝ → ℕ → Ω → ℝ) (δ : ℝ) : ℕ → Ω → Set ℝ
  | 0, _ => Set.Icc 0 1
  | t + 1, ω =>
    bettingCS pop I q bet δ (t + 1) ω ∩ logicalCS pop I (t + 1) ω ∩
      combinedCS pop I q bet δ t ω

/-- Definitional recursion for `combinedCS`. -/
lemma combinedCS_def {N : ℕ} {Ω : Type*} (pop : AuditPopulation N) (I : ℕ → Ω → Fin N)
    (q : ℕ → Ω → Fin N → ℝ) (bet : ℝ → ℕ → Ω → ℝ) (δ : ℝ) (t : ℕ) (ω : Ω) :
    combinedCS pop I q bet δ t ω = match t with
      | 0 => Set.Icc 0 1
      | k + 1 => bettingCS pop I q bet δ (k + 1) ω ∩ logicalCS pop I (k + 1) ω ∩
          combinedCS pop I q bet δ k ω := by
  cases t <;> rfl

/-- At `t = 0`, `combinedCS` equals `Set.Icc 0 1`. -/
@[simp, grind =]
lemma combinedCS_zero {N : ℕ} {Ω : Type*} (pop : AuditPopulation N) (I : ℕ → Ω → Fin N)
    (q : ℕ → Ω → Fin N → ℝ) (bet : ℝ → ℕ → Ω → ℝ) (δ : ℝ) (ω : Ω) :
    combinedCS pop I q bet δ 0 ω = Set.Icc 0 1 :=
  rfl

/-- Successor recurrence for `combinedCS`. -/
@[simp, grind =]
lemma combinedCS_succ {N : ℕ} {Ω : Type*} (pop : AuditPopulation N) (I : ℕ → Ω → Fin N)
    (q : ℕ → Ω → Fin N → ℝ) (bet : ℝ → ℕ → Ω → ℝ) (δ : ℝ) (t : ℕ) (ω : Ω) :
    combinedCS pop I q bet δ (t + 1) ω = bettingCS pop I q bet δ (t + 1) ω ∩
      logicalCS pop I (t + 1) ω ∩ combinedCS pop I q bet δ t ω :=
  rfl

/-- Membership characterization for `combinedCS`. -/
theorem mem_combinedCS_iff {N : ℕ} {Ω : Type*} {pop : AuditPopulation N} {I : ℕ → Ω → Fin N}
    {q : ℕ → Ω → Fin N → ℝ} {bet : ℝ → ℕ → Ω → ℝ} {δ : ℝ} {t : ℕ} {ω : Ω} {m : ℝ} :
    m ∈ combinedCS pop I q bet δ t ω ↔ m ∈ Set.Icc 0 1 ∧ ∀ s ∈ Finset.Icc 1 t,
      m ∈ bettingCS pop I q bet δ s ω ∧ m ∈ logicalCS pop I s ω := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [combinedCS_succ, Set.mem_inter_iff, Set.mem_inter_iff, ih]
    refine ⟨fun ⟨⟨hb, hl⟩, ⟨hm01, hall⟩⟩ ↦ ⟨hm01, fun s hs ↦ ?_⟩, fun ⟨hm01, hall⟩ ↦
      ⟨hall (t + 1) (Finset.mem_Icc.mpr ⟨Nat.succ_pos t, le_rfl⟩),
        ⟨hm01, fun s hs ↦ hall s (Finset.Icc_subset_Icc_right (Nat.le_succ t) hs)⟩⟩⟩
    rcases Nat.of_le_succ (Finset.mem_Icc.mp hs).2 with hle | rfl
    · exact hall s (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hs).1, hle⟩)
    · exact ⟨hb, hl⟩

/-- `combinedCS` is antitone in time `t : ℕ`. -/
theorem combinedCS_antitone {N : ℕ} {Ω : Type*} (pop : AuditPopulation N) (I : ℕ → Ω → Fin N)
    (q : ℕ → Ω → Fin N → ℝ) (bet : ℝ → ℕ → Ω → ℝ) (δ : ℝ) :
    Antitone (combinedCS pop I q bet δ) :=
  antitone_nat_of_succ_le fun t ω _ hmem ↦ (combinedCS_succ pop I q bet δ t ω ▸ hmem).2

/-- For `1 ≤ t`, `combinedCS` is contained in `bettingCS`. -/
theorem combinedCS_subset_bettingCS {N : ℕ} {Ω : Type*} (pop : AuditPopulation N)
    (I : ℕ → Ω → Fin N) (q : ℕ → Ω → Fin N → ℝ) (bet : ℝ → ℕ → Ω → ℝ) (δ : ℝ) {t : ℕ}
    (ht : 1 ≤ t) (ω : Ω) :
    combinedCS pop I q bet δ t ω ⊆ bettingCS pop I q bet δ t ω :=
  fun _ hm ↦ ((mem_combinedCS_iff.mp hm).2 t (Finset.mem_Icc.mpr ⟨ht, le_rfl⟩)).1

/-- For `1 ≤ t`, `combinedCS` is contained in `logicalCS`. -/
theorem combinedCS_subset_logicalCS {N : ℕ} {Ω : Type*} (pop : AuditPopulation N)
    (I : ℕ → Ω → Fin N) (q : ℕ → Ω → Fin N → ℝ) (bet : ℝ → ℕ → Ω → ℝ) (δ : ℝ) {t : ℕ}
    (ht : 1 ≤ t) (ω : Ω) :
    combinedCS pop I q bet δ t ω ⊆ logicalCS pop I t ω :=
  fun _ hm ↦ ((mem_combinedCS_iff.mp hm).2 t (Finset.mem_Icc.mpr ⟨ht, le_rfl⟩)).2

/-- For `1 ≤ t`, `combinedCS` has width at most that of `bettingCS`. -/
theorem setWidth_combinedCS_le_bettingCS {N : ℕ} {Ω : Type*} (pop : AuditPopulation N)
    (I : ℕ → Ω → Fin N) (q : ℕ → Ω → Fin N → ℝ) (bet : ℝ → ℕ → Ω → ℝ) (δ : ℝ) {t : ℕ}
    (ht : 1 ≤ t) (ω : Ω) :
    setWidth (combinedCS pop I q bet δ t ω) ≤ setWidth (bettingCS pop I q bet δ t ω) :=
  Metric.diam_mono (combinedCS_subset_bettingCS pop I q bet δ ht ω)
    ((Metric.isBounded_Icc 0 1).subset (bettingCS_subset_Icc pop I q bet δ t ω))

/-- For `1 ≤ t`, `combinedCS` has width at most that of `logicalCS`. -/
theorem setWidth_combinedCS_le_logicalCS {N : ℕ} {Ω : Type*} (pop : AuditPopulation N)
    (I : ℕ → Ω → Fin N) (q : ℕ → Ω → Fin N → ℝ) (bet : ℝ → ℕ → Ω → ℝ) (δ : ℝ) {t : ℕ}
    (ht : 1 ≤ t) (ω : Ω) :
    setWidth (combinedCS pop I q bet δ t ω) ≤ setWidth (logicalCS pop I t ω) :=
  Metric.diam_mono (combinedCS_subset_logicalCS pop I q bet δ ht ω) (Metric.isBounded_Icc _ _)

section CombinedCSValidity

variable {N : ℕ} [NeZero N] {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ}
  {P : Measure Ω} [IsProbabilityMeasure P] {pop : AuditPopulation N} {I : ℕ → Ω → Fin N}
  {q : ℕ → Ω → Fin N → ℝ} {bet : ℝ → ℕ → Ω → ℝ}

/-- **Confidence sequence validity of `combinedCS`** with zero union-bound loss. -/
theorem combinedCS_isAuditConfidenceSeq (hWoR : IsSequentialWoRSampling ℱ P I q)
    (hsupp : ∀ t ∈ Finset.Icc 1 N,
      ∀ᵐ ω ∂P, ∀ i ∈ remainingIndices I t ω, pop.weight i * pop.f i ≠ 0 → q t ω i ≠ 0)
    (hbet_meas : ∀ t ∈ Finset.Icc 1 N, StronglyMeasurable[ℱ (t - 1)] (bet pop.mStar t))
    (hbet_fac : ∀ t ∈ Finset.Icc 1 N, 0 ≤ᵐ[P] fun ω ↦
      1 + bet pop.mStar t ω * (worObs pop I q t ω - worRemMean pop I t ω pop.mStar))
    {δ : ℝ} (hδ : 0 < δ) :
    IsAuditConfidenceSeq ℱ P N (combinedCS pop I q bet δ) pop.mStar δ := by
  have hbetCS := bettingCS_isAuditConfidenceSeq hWoR hsupp hbet_meas hbet_fac hδ
  have hlogCS := logicalCS_isAuditConfidenceSeq (pop := pop) hWoR
  refine ⟨fun t ht ↦ ?_, ?_⟩
  · have hset : {ω | pop.mStar ∈ combinedCS pop I q bet δ t ω} =
        ⋂ s ∈ Finset.Icc 1 t, ({ω | pop.mStar ∈ bettingCS pop I q bet δ s ω} ∩
          {ω | pop.mStar ∈ logicalCS pop I s ω}) := by
      ext ω; simp [mem_combinedCS_iff, pop.mStar_mem_Icc]
    refine hset ▸ Finset.measurableSet_biInter _ fun s hs ↦ ?_
    have hsN : s ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hs).1,
      (Finset.mem_Icc.mp hs).2.trans (Finset.mem_Icc.mp ht).2⟩
    exact ℱ.mono (Finset.mem_Icc.mp hs).2 _
      ((hbetCS.measurableSet_mem hsN).inter (hlogCS.measurableSet_mem hsN))
  · have hsub : {ω | ∃ t ∈ Finset.Icc 1 N, pop.mStar ∉ combinedCS pop I q bet δ t ω} ⊆
        {ω | ∃ t ∈ Finset.Icc 1 N, pop.mStar ∉ bettingCS pop I q bet δ t ω} ∪
          {ω | ∃ t ∈ Finset.Icc 1 N, pop.mStar ∉ logicalCS pop I t ω} := by
      rintro ω ⟨t, ht, hnot⟩
      rw [mem_combinedCS_iff] at hnot
      push Not at hnot
      obtain ⟨s, hs, hms⟩ := hnot pop.mStar_mem_Icc
      have hsN : s ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hs).1,
        (Finset.mem_Icc.mp hs).2.trans (Finset.mem_Icc.mp ht).2⟩
      by_cases hb : pop.mStar ∈ bettingCS pop I q bet δ s ω
      · exact Or.inr ⟨s, hsN, hms hb⟩
      · exact Or.inl ⟨s, hsN, hb⟩
    have hlog0 : P {ω | ∃ t ∈ Finset.Icc 1 N, pop.mStar ∉ logicalCS pop I t ω} = 0 :=
      (measureReal_eq_zero_iff).mp
        (le_antisymm hlogCS.measureReal_exists_notMem_le measureReal_nonneg)
    have hmeas_le : P {ω | ∃ t ∈ Finset.Icc 1 N, pop.mStar ∉ combinedCS pop I q bet δ t ω} ≤
        P {ω | ∃ t ∈ Finset.Icc 1 N, pop.mStar ∉ bettingCS pop I q bet δ t ω} := by
      calc P {ω | ∃ t ∈ Finset.Icc 1 N, pop.mStar ∉ combinedCS pop I q bet δ t ω}
          ≤ P ({ω | ∃ t ∈ Finset.Icc 1 N, pop.mStar ∉ bettingCS pop I q bet δ t ω} ∪
              {ω | ∃ t ∈ Finset.Icc 1 N, pop.mStar ∉ logicalCS pop I t ω}) := measure_mono hsub
        _ ≤ P {ω | ∃ t ∈ Finset.Icc 1 N, pop.mStar ∉ bettingCS pop I q bet δ t ω} +
            P {ω | ∃ t ∈ Finset.Icc 1 N, pop.mStar ∉ logicalCS pop I t ω} := measure_union_le _ _
        _ = P {ω | ∃ t ∈ Finset.Icc 1 N, pop.mStar ∉ bettingCS pop I q bet δ t ω} := by
            rw [hlog0, add_zero]
    exact (ENNReal.toReal_mono (measure_ne_top P _) hmeas_le).trans
      hbetCS.measureReal_exists_notMem_le

/-- **Finite-horizon `(ε, δ)`-RLFA guarantee for `combinedCS`**: when all indices are exhausted
by time `N`, stopping `combinedCS` at `auditStoppingTime` yields an `(ε, δ)`-RLFA for all `0 ≤ ε`
and `0 < δ`. -/
theorem combinedCS_isRLFA_of_empty_horizon (hWoR : IsSequentialWoRSampling ℱ P I q)
    (hsupp : ∀ t ∈ Finset.Icc 1 N,
      ∀ᵐ ω ∂P, ∀ i ∈ remainingIndices I t ω, pop.weight i * pop.f i ≠ 0 → q t ω i ≠ 0)
    (hbet_meas : ∀ t ∈ Finset.Icc 1 N, StronglyMeasurable[ℱ (t - 1)] (bet pop.mStar t))
    (hbet_fac : ∀ t ∈ Finset.Icc 1 N, 0 ≤ᵐ[P] fun ω ↦
      1 + bet pop.mStar t ω * (worObs pop I q t ω - worRemMean pop I t ω pop.mStar))
    (hempty : ∀ ω, remainingIndices I (N + 1) ω = ∅) {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 < δ) :
    IsRLFA P (fun ω ↦ combinedCS pop I q bet δ
      (auditStoppingTime N (combinedCS pop I q bet δ) ε ω) ω) pop.mStar ε δ := by
  refine isRLFA_stopped_of_isAuditConfidenceSeq
    (combinedCS_isAuditConfidenceSeq hWoR hsupp hbet_meas hbet_fac hδ) fun ω ↦
      ⟨N, Finset.mem_Icc.mpr ⟨NeZero.one_le, le_rfl⟩, ?_⟩
  calc setWidth (combinedCS pop I q bet δ N ω)
      ≤ setWidth (logicalCS pop I N ω) :=
        setWidth_combinedCS_le_logicalCS pop I q bet δ NeZero.one_le ω
    _ = 0 := by rw [setWidth_logicalCS, hempty ω, Finset.sum_empty]
    _ ≤ ε := hε

end CombinedCSValidity

/-- **End-to-end concrete RLFA witness** on `(WoRSpace 3, benchmarkPropMMeasure,
benchmarkAuditPop3)` combining `bettingCS` with `safeApproxKellyBet` and `logicalCS` for all
`0 ≤ ε` and `0 < δ`. -/
theorem benchmark_combinedCS_isRLFA {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 < δ) :
    let pop := benchmarkAuditPop3
    let I := worSpaceIndex 3
    let q := worSpaceStrategy 3 (propMAdaptiveRule pop)
    let C := combinedCS pop I q (safeApproxKellyBet pop I q) δ
    IsRLFA benchmarkPropMMeasure (fun ω ↦ C (auditStoppingTime 3 C ε ω) ω) pop.mStar ε δ :=
  combinedCS_isRLFA_of_empty_horizon isSequentialWoRSampling_benchmarkPropMMeasure
    (fun _ ht ↦ Eventually.of_forall fun ω _ hi _ ↦
      propMSupport_of_worSpace benchmarkAuditPop3 ht ω hi)
    (fun _ ht ↦ stronglyMeasurable_safeApproxKellyBet
      isSequentialWoRSampling_benchmarkPropMMeasure benchmarkAuditPop3.mStar ht)
    (fun t _ ↦ Eventually.of_forall fun ω ↦
      (one_add_safeApproxKellyBet_mul_pos benchmarkAuditPop3 (worSpaceIndex 3)
        (worSpaceStrategy 3 (propMAdaptiveRule benchmarkAuditPop3))
        benchmarkAuditPop3.mStar t ω).le)
    (fun ω ↦ remainingIndices_worSpaceIndex_succ_N_eq_empty ω) hε hδ

end

end Papers.arxiv_2305_06884
