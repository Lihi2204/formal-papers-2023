module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Kosmas, Özlem Ergun, "When Should
   the FDA Inspect Pharmaceutical Manufacturing Facilities to Better Mitigate Drug Shortages?",
   arXiv:2310.15146 (v1), https://arxiv.org/abs/2310.15146. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecificLimits.Basic
public import Papers.arxiv_2310_15146.ConditionalPlans
public import Papers.arxiv_2310_15146.InspectionOutcomes

/-!
# Expected Time to Disruption, Benchmark Matrix Verification, and Optimal Inspection Times

This module formalizes the expected-time-to-disruption (ETD) hitting-time system and baseline
inspection rule, global structural verification of the benchmark transition matrix $P^1(ni)$, and
exact optimality proofs for all recommended inspection times in Table 1 from Daniel Kosmas and
Özlem Ergun, *When Should the FDA Inspect Pharmaceutical Manufacturing Facilities to Better
Mitigate Drug Shortages?* (`arXiv:2310.15146v1`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2310.15146».IsHittingTimeVector`,
  `Papers.«arxiv-2310.15146».expectedDisruptionTime`,
  `Papers.«arxiv-2310.15146».existsUnique_isHittingTimeVector`: operational hitting-time linear
  system $\mu_S = 1 + \sum_{S' \in \{N, V, O\}} p_{SS'} \mu_{S'}$ for reaching $\{D, C\}$, its
  closed-form backward-substitution solution, and uniqueness when $p_{SS} < 1$.
- `Papers.«arxiv-2310.15146».etdInspectionTime`,
  `Papers.«arxiv-2310.15146».etdInspectionTime_lt_expectedDisruptionTime`,
  `Papers.«arxiv-2310.15146».lt_expectedDisruptionTime_iff_le_etdInspectionTime`: ETD baseline
  inspection period $t_E = \lceil \mu_N \rceil - 1$ and its characterization as the largest
  integer strictly less than $\mu_N$.
- `Papers.«arxiv-2310.15146».benchmarkPIC`,
  `Papers.«arxiv-2310.15146».hasSum_survivalProb_benchmarkMatrixP1`,
  `Papers.«arxiv-2310.15146».etdInspectionTime_benchmarkMatrixP1`: benchmark closure vector
  $(0, 0.3, 1)$, infinite survival-series identity $\sum_{k=0}^\infty \mathbb{P}(\tau > k) = \mu_N
  = 138/7$, and exact baseline period $t_E = 19$ for $P^1(ni)$.
- `Papers.«arxiv-2310.15146».benchmarkP1_monotoneOn_obsProbDR`,
  `Papers.«arxiv-2310.15146».benchmarkP1_monotoneOn_obsProbCR`,
  `Papers.«arxiv-2310.15146».benchmarkP1_antitoneOn_obsProbNR`,
  `Papers.«arxiv-2310.15146».benchmarkP1_monotoneOn_obsProbCRGivenI`,
  `Papers.«arxiv-2310.15146».benchmarkP1_monotoneOn_obsProbNR_mul_obsProbCRGivenI`,
  `Papers.«arxiv-2310.15146».benchmarkP1_repaired_rate_cond`: global verification of all sequence
  monotonicity and aligned rate-increment assumptions on $P^1(ni)$ across all periods $t \ge 1$
  and penalties $d \ge 14$.
- `Papers.«arxiv-2310.15146».IsRecommendedBaseTime`,
  `Papers.«arxiv-2310.15146».IsRecommendedOutcomeTime`,
  `Papers.«arxiv-2310.15146».table_inspect_p1`: exact stopping-threshold and strict global
  optimality proofs for all five rows $d \in \{14, 18, 22, 26, 30\}$ of the $P^1(ni)$ recommended
  inspection table.

## Source correspondence

Source file: `main.tex` (`arXiv:2310.15146v1`):

- Section 6 (`\label{sec:numres}`, line 318) and Appendix A (`\label{app:notation}`, Table 3
  `\label{tab:noteset3}`): `IsHittingTimeVector`, `isHittingTimeVector_iff_pos_support`,
  `expectedDisruptionTime`, `existsUnique_isHittingTimeVector`, `etdInspectionTime`,
  `etdInspectionTime_lt_expectedDisruptionTime`,
  `lt_expectedDisruptionTime_iff_le_etdInspectionTime`.
- Section 6.1 (`\label{ssec:base}`, lines 324–337): `benchmarkPIC`,
  `isInspectionClosureProb_benchmarkPIC`, `expectedDisruptionTime_benchmarkMatrixP1`,
  `hasSum_survivalProb_benchmarkMatrixP1`, `etdInspectionTime_benchmarkMatrixP1`,
  `benchmarkP1_obsProbNR_pos`, `benchmarkP1_monotoneOn_obsProbDR`,
  `benchmarkP1_monotoneOn_obsProbCR`, `benchmarkP1_antitoneOn_obsProbNR`,
  `benchmarkP1_monotoneOn_obsProbCRGivenI`, `benchmarkP1_monotoneOn_obsProbNR_mul_obsProbCRGivenI`,
  `benchmarkP1_repaired_rate_cond`.
- Section 6.1 Table 1 (`\label{tbl:inspect_p1}`, lines 339–354): `outcomeValueRec_succ_sub`,
  `IsRecommendedBaseTime`, `IsRecommendedOutcomeTime`, `table_inspect_p1_d14`,
  `table_inspect_p1_d18`, `table_inspect_p1_d22`, `table_inspect_p1_d26`, `table_inspect_p1_d30`,
  `table_inspect_p1`.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2310_15146

/-! ### Expected time to unexpected disruption ($\mu_S$) and ETD inspection rule ($t_E$) -/

/-- First-step linear system $\mu_S = 1 + \sum_{S' \in \{N, V, O\}} p_{SS'} \mu_{S'}$ characterizing
the expected number of periods until reaching an unexpected-disruption state $\{D, C\}$ from each
operational state $S \in \{N, V, O\}$. -/
def IsHittingTimeVector (P : Matrix FacilityState FacilityState ℝ) (μ : OpState → ℝ) : Prop :=
  ∀ S : OpState, μ S = 1 + ∑ S' : OpState, P S.toFacilityState S'.toFacilityState * μ S'

lemma isHittingTimeVector_def (P : Matrix FacilityState FacilityState ℝ) (μ : OpState → ℝ) :
    IsHittingTimeVector P μ =
      (∀ S : OpState, μ S = 1 + ∑ S' : OpState, P S.toFacilityState S'.toFacilityState * μ S') := by
  rfl

@[simp, grind =]
lemma isHittingTimeVector_iff {P : Matrix FacilityState FacilityState ℝ} {μ : OpState → ℝ} :
    IsHittingTimeVector P μ ↔
      ∀ S : OpState, μ S = 1 + ∑ S' : OpState, P S.toFacilityState S'.toFacilityState * μ S' := by
  rfl

/-- Under `IsDegradationMatrix P`, summing over all operational states in `IsHittingTimeVector` is
equivalent to summing over positive-probability operational transitions $\{S' : p_{SS'} > 0\}$. -/
lemma isHittingTimeVector_iff_pos_support {P : Matrix FacilityState FacilityState ℝ}
    (hP : IsDegradationMatrix P) {μ : OpState → ℝ} :
    IsHittingTimeVector P μ ↔
      ∀ S : OpState,
        μ S = 1 + ∑ S' ∈ Finset.univ.filter
          (fun S' : OpState ↦ 0 < P S.toFacilityState S'.toFacilityState),
            P S.toFacilityState S'.toFacilityState * μ S' := by
  rw [isHittingTimeVector_iff]
  refine forall_congr' fun S ↦ ?_
  have hsum :
      ∑ S' ∈ Finset.univ.filter (fun S' : OpState ↦ 0 < P S.toFacilityState S'.toFacilityState),
          P S.toFacilityState S'.toFacilityState * μ S' =
        ∑ S' : OpState, P S.toFacilityState S'.toFacilityState * μ S' := by
    refine Finset.sum_subset (Finset.filter_subset _ _) fun S' _ hnot ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
    have hzero : P S.toFacilityState S'.toFacilityState = 0 :=
      le_antisymm hnot (hP.nonneg _ _)
    rw [hzero, zero_mul]
  rw [hsum]

/-- Closed-form backward-substitution vector $\mu_S$ solving the upper-triangular operational
hitting-time linear system for `P`. -/
noncomputable def expectedDisruptionTime (P : Matrix FacilityState FacilityState ℝ) :
    OpState → ℝ :=
  let μO := 1 / (1 - P .O .O)
  let μV := (1 + P .V .O * μO) / (1 - P .V .V)
  let μN := (1 + P .N .V * μV + P .N .O * μO) / (1 - P .N .N)
  fun | .N => μN | .V => μV | .O => μO

lemma expectedDisruptionTime_O (P : Matrix FacilityState FacilityState ℝ) :
    expectedDisruptionTime P .O = 1 / (1 - P .O .O) := by rfl

lemma expectedDisruptionTime_V (P : Matrix FacilityState FacilityState ℝ) :
    expectedDisruptionTime P .V =
      (1 + P .V .O * expectedDisruptionTime P .O) / (1 - P .V .V) := by rfl

lemma expectedDisruptionTime_N (P : Matrix FacilityState FacilityState ℝ) :
    expectedDisruptionTime P .N =
      (1 + P .N .V * expectedDisruptionTime P .V + P .N .O * expectedDisruptionTime P .O) /
        (1 - P .N .N) := by rfl

/-- When `P` is a degradation matrix with $p_{SS} < 1$ for every operational state $S$,
`expectedDisruptionTime P` satisfies `IsHittingTimeVector P`. -/
theorem isHittingTimeVector_expectedDisruptionTime {P : Matrix FacilityState FacilityState ℝ}
    (hP : IsDegradationMatrix P)
    (hdiag : ∀ S : OpState, P S.toFacilityState S.toFacilityState < 1) :
    IsHittingTimeVector P (expectedDisruptionTime P) := by
  have hO : 1 - P .O .O ≠ 0 := sub_ne_zero.mpr (ne_of_gt (hdiag .O))
  have hV : 1 - P .V .V ≠ 0 := sub_ne_zero.mpr (ne_of_gt (hdiag .V))
  have hN : 1 - P .N .N ≠ 0 := sub_ne_zero.mpr (ne_of_gt (hdiag .N))
  rw [isHittingTimeVector_iff]
  intro S
  cases S with
  | O =>
    simp only [sum_opState, OpState.toFacilityState_O, OpState.toFacilityState_N,
      OpState.toFacilityState_V, hP.apply_O_N, hP.apply_O_V, zero_mul, zero_add]
    rw [expectedDisruptionTime_O]
    field_simp [hO]
    ring
  | V =>
    simp only [sum_opState, OpState.toFacilityState_V, OpState.toFacilityState_N,
      OpState.toFacilityState_O, hP.apply_V_N, zero_mul, zero_add]
    rw [expectedDisruptionTime_V]
    field_simp [hV]
    ring
  | N =>
    simp only [sum_opState, OpState.toFacilityState_N, OpState.toFacilityState_V,
      OpState.toFacilityState_O]
    rw [expectedDisruptionTime_N]
    field_simp [hN]
    ring

/-- Uniqueness of the operational hitting-time solution when $p_{SS} < 1$ for all $S$. -/
theorem eq_expectedDisruptionTime_of_isHittingTimeVector {P : Matrix FacilityState FacilityState ℝ}
    (hP : IsDegradationMatrix P)
    (hdiag : ∀ S : OpState, P S.toFacilityState S.toFacilityState < 1)
    {μ : OpState → ℝ} (hμ : IsHittingTimeVector P μ) :
    μ = expectedDisruptionTime P := by
  rw [isHittingTimeVector_iff] at hμ
  have hO_ne : 1 - P .O .O ≠ 0 := sub_ne_zero.mpr (ne_of_gt (hdiag .O))
  have hV_ne : 1 - P .V .V ≠ 0 := sub_ne_zero.mpr (ne_of_gt (hdiag .V))
  have hN_ne : 1 - P .N .N ≠ 0 := sub_ne_zero.mpr (ne_of_gt (hdiag .N))
  have eqO : μ .O = expectedDisruptionTime P .O := by
    have h := hμ .O
    simp only [sum_opState, OpState.toFacilityState_O, OpState.toFacilityState_N,
      OpState.toFacilityState_V, hP.apply_O_N, hP.apply_O_V, zero_mul, zero_add] at h
    rw [expectedDisruptionTime_O, eq_div_iff hO_ne]
    linarith
  have eqV : μ .V = expectedDisruptionTime P .V := by
    have h := hμ .V
    simp only [sum_opState, OpState.toFacilityState_V, OpState.toFacilityState_N,
      OpState.toFacilityState_O, hP.apply_V_N, zero_mul, zero_add, eqO] at h
    rw [expectedDisruptionTime_V, eq_div_iff hV_ne]
    linarith
  have eqN : μ .N = expectedDisruptionTime P .N := by
    have h := hμ .N
    simp only [sum_opState, OpState.toFacilityState_N, OpState.toFacilityState_V,
      OpState.toFacilityState_O, eqV, eqO] at h
    rw [expectedDisruptionTime_N, eq_div_iff hN_ne]
    linarith
  ext S; cases S <;> assumption

/-- Existence and uniqueness of the solution to `IsHittingTimeVector P` for any degradation matrix
with $p_{SS} < 1$ on operational states. -/
theorem existsUnique_isHittingTimeVector {P : Matrix FacilityState FacilityState ℝ}
    (hP : IsDegradationMatrix P)
    (hdiag : ∀ S : OpState, P S.toFacilityState S.toFacilityState < 1) :
    ∃! μ : OpState → ℝ, IsHittingTimeVector P μ :=
  ⟨expectedDisruptionTime P, isHittingTimeVector_expectedDisruptionTime hP hdiag,
    fun _ hμ ↦ eq_expectedDisruptionTime_of_isHittingTimeVector hP hdiag hμ⟩

/-- Under `IsDegradationMatrix P` and $p_{SS} < 1$, every operational state has expected disruption
time $\mu_S \ge 1$. -/
theorem one_le_expectedDisruptionTime {P : Matrix FacilityState FacilityState ℝ}
    (hP : IsDegradationMatrix P)
    (hdiag : ∀ S : OpState, P S.toFacilityState S.toFacilityState < 1) (S : OpState) :
    1 ≤ expectedDisruptionTime P S := by
  have hO_pos : 0 < 1 - P .O .O := sub_pos.mpr (hdiag .O)
  have hV_pos : 0 < 1 - P .V .V := sub_pos.mpr (hdiag .V)
  have hN_pos : 0 < 1 - P .N .N := sub_pos.mpr (hdiag .N)
  have hO : 1 ≤ expectedDisruptionTime P .O := by
    rw [expectedDisruptionTime_O, one_le_div hO_pos]
    linarith [hP.nonneg .O .O]
  have hV : 1 ≤ expectedDisruptionTime P .V := by
    rw [expectedDisruptionTime_V, one_le_div hV_pos]
    have hmul : 0 ≤ P .V .O * expectedDisruptionTime P .O :=
      mul_nonneg (hP.nonneg .V .O) (by linarith)
    linarith [hP.nonneg .V .V]
  have hN : 1 ≤ expectedDisruptionTime P .N := by
    rw [expectedDisruptionTime_N, one_le_div hN_pos]
    have hmulV : 0 ≤ P .N .V * expectedDisruptionTime P .V :=
      mul_nonneg (hP.nonneg .N .V) (by linarith)
    have hmulO : 0 ≤ P .N .O * expectedDisruptionTime P .O :=
      mul_nonneg (hP.nonneg .N .O) (by linarith)
    linarith [hP.nonneg .N .N]
  cases S <;> assumption

/-- Baseline ETD inspection period $t_E = \lceil \mu_N \rceil - 1$ starting from state `N`. -/
noncomputable def etdInspectionTime (P : Matrix FacilityState FacilityState ℝ) : ℕ :=
  ⌈expectedDisruptionTime P .N⌉₊ - 1

lemma etdInspectionTime_def (P : Matrix FacilityState FacilityState ℝ) :
    etdInspectionTime P = ⌈expectedDisruptionTime P .N⌉₊ - 1 := by rfl

/-- Under `IsDegradationMatrix P` and $p_{SS} < 1$, the ETD inspection period $t_E$ is strictly
less than the expected disruption time $\mu_N$. -/
theorem etdInspectionTime_lt_expectedDisruptionTime {P : Matrix FacilityState FacilityState ℝ}
    (hP : IsDegradationMatrix P)
    (hdiag : ∀ S : OpState, P S.toFacilityState S.toFacilityState < 1) :
    (etdInspectionTime P : ℝ) < expectedDisruptionTime P .N := by
  have hge1 : 1 ≤ expectedDisruptionTime P .N := one_le_expectedDisruptionTime hP hdiag .N
  have hceil_pos : 1 ≤ ⌈expectedDisruptionTime P .N⌉₊ := by
    rw [Nat.one_le_iff_ne_zero, ne_eq, Nat.ceil_eq_zero, not_le]
    linarith
  rw [etdInspectionTime_def, ← Nat.lt_ceil]
  omega

/-- Exact greatest-integer characterization of $t_E = \lceil \mu_N \rceil - 1$: for any degradation
matrix with $p_{SS} < 1$ and any $k \in \mathbb{N}$, $k < \mu_N$ holds if and only if
$k \le t_E$. -/
theorem lt_expectedDisruptionTime_iff_le_etdInspectionTime
    {P : Matrix FacilityState FacilityState ℝ} (hP : IsDegradationMatrix P)
    (hdiag : ∀ S : OpState, P S.toFacilityState S.toFacilityState < 1) (k : ℕ) :
    (k : ℝ) < expectedDisruptionTime P .N ↔ k ≤ etdInspectionTime P := by
  have hge1 : 1 ≤ expectedDisruptionTime P .N := one_le_expectedDisruptionTime hP hdiag .N
  have hceil_pos : 1 ≤ ⌈expectedDisruptionTime P .N⌉₊ := by
    rw [Nat.one_le_iff_ne_zero, ne_eq, Nat.ceil_eq_zero, not_le]
    linarith
  rw [etdInspectionTime_def, ← Nat.lt_ceil]
  omega

/-! ### Exact spectral belief trajectory and ETD evaluation on $P^1(ni)$ -/

/-- Benchmark mandatory inspection-closure probabilities $(p_{NIC}, p_{VIC}, p_{OIC}) =
(0, 0.3, 1)$ used in the computational study. -/
noncomputable def benchmarkPIC : OpState → ℝ
  | .N => 0 | .V => 3 / 10 | .O => 1

lemma benchmarkPIC_def (S : OpState) :
    benchmarkPIC S = match S with | .N => 0 | .V => 3 / 10 | .O => 1 := by rfl

@[simp, grind =] lemma benchmarkPIC_N : benchmarkPIC .N = 0 := by rfl
@[simp, grind =] lemma benchmarkPIC_V : benchmarkPIC .V = 3 / 10 := by rfl
@[simp, grind =] lemma benchmarkPIC_O : benchmarkPIC .O = 1 := by rfl

/-- `benchmarkPIC` is a valid inspection-closure probability vector in $[0, 1]^3$. -/
theorem isInspectionClosureProb_benchmarkPIC : IsInspectionClosureProb benchmarkPIC := by
  rw [isInspectionClosureProb_iff]
  intro S; cases S <;> norm_num [benchmarkPIC_def, Set.mem_Icc]

lemma benchmarkMatrixP1_diag_lt_one (S : OpState) :
    benchmarkMatrixP1 S.toFacilityState S.toFacilityState < 1 := by
  cases S <;> norm_num [benchmarkMatrixP1_apply]

/-- Exact expected disruption times $(\mu_N, \mu_V, \mu_O) = (138/7, 58/7, 4)$ for $P^1(ni)$. -/
theorem expectedDisruptionTime_benchmarkMatrixP1 :
    expectedDisruptionTime benchmarkMatrixP1 .O = 4 ∧
      expectedDisruptionTime benchmarkMatrixP1 .V = 58 / 7 ∧
      expectedDisruptionTime benchmarkMatrixP1 .N = 138 / 7 := by
  have hO : expectedDisruptionTime benchmarkMatrixP1 .O = 4 := by
    rw [expectedDisruptionTime_O]; norm_num [benchmarkMatrixP1_apply]
  have hV : expectedDisruptionTime benchmarkMatrixP1 .V = 58 / 7 := by
    rw [expectedDisruptionTime_V, hO]; norm_num [benchmarkMatrixP1_apply]
  have hN : expectedDisruptionTime benchmarkMatrixP1 .N = 138 / 7 := by
    rw [expectedDisruptionTime_N, hV, hO]; norm_num [benchmarkMatrixP1_apply]
  exact ⟨hO, hV, hN⟩

/-- Exact baseline ETD inspection period $t_E = 19$ for $P^1(ni)$. -/
theorem etdInspectionTime_benchmarkMatrixP1 : etdInspectionTime benchmarkMatrixP1 = 19 := by
  rw [etdInspectionTime_def, expectedDisruptionTime_benchmarkMatrixP1.2.2]
  have hceil : ⌈(138 / 7 : ℝ)⌉₊ = 20 := by
    refine le_antisymm ?_ ?_
    · rw [Nat.ceil_le]; norm_num
    · change 19 < ⌈(138 / 7 : ℝ)⌉₊; rw [Nat.lt_ceil]; norm_num
  rw [hceil]

private noncomputable def p1X (n : ℕ) : ℝ := (66 / 73 : ℝ) ^ n
private noncomputable def p1Y (n : ℕ) : ℝ := (60 / 73 : ℝ) ^ n

private noncomputable def p1Weight (n : ℕ) : OpState → ℝ
  | .N => 26
  | .V => 26 * (1 - p1X n)
  | .O => 18 - 39 * p1X n + 21 * p1Y n

private noncomputable def p1TotalWeight (n : ℕ) : ℝ :=
  70 - 65 * p1X n + 21 * p1Y n

private lemma p1X_pos (n : ℕ) : 0 < p1X n := pow_pos (by norm_num) n
private lemma p1Y_pos (n : ℕ) : 0 < p1Y n := pow_pos (by norm_num) n

private lemma p1X_le_one (n : ℕ) : p1X n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)

private lemma p1Y_le_p1X (n : ℕ) : p1Y n ≤ p1X n :=
  pow_le_pow_left₀ (by norm_num) (by norm_num) n

private lemma p1X_succ (n : ℕ) : p1X (n + 1) = 66 / 73 * p1X n := by
  simp [p1X, pow_succ, mul_comm]

private lemma p1Y_succ (n : ℕ) : p1Y (n + 1) = 60 / 73 * p1Y n := by
  simp [p1Y, pow_succ, mul_comm]

private lemma p1TotalWeight_pos (n : ℕ) : 0 < p1TotalWeight n := by
  unfold p1TotalWeight
  linarith [p1X_le_one n, p1Y_pos n]

private lemma p1_entry_NN : benchmarkMatrixP1 .N .N = 73 / 80 := by
  norm_num [benchmarkMatrixP1_apply]
private lemma p1_entry_NV : benchmarkMatrixP1 .N .V = 7 / 80 := by
  norm_num [benchmarkMatrixP1_apply]
private lemma p1_entry_NO : benchmarkMatrixP1 .N .O = 0 := by norm_num [benchmarkMatrixP1_apply]
private lemma p1_entry_VV : benchmarkMatrixP1 .V .V = 66 / 80 := by
  norm_num [benchmarkMatrixP1_apply]
private lemma p1_entry_VO : benchmarkMatrixP1 .V .O = 9 / 80 := by
  norm_num [benchmarkMatrixP1_apply]
private lemma p1_entry_OO : benchmarkMatrixP1 .O .O = 60 / 80 := by
  norm_num [benchmarkMatrixP1_apply]

private lemma p1_iterate_beliefUpdate_and_probNR (n : ℕ) :
    (∀ S : OpState,
      ((beliefUpdate benchmarkMatrixP1)^[n] initialOpBelief) S =
        p1Weight n S / p1TotalWeight n) ∧
      probNR benchmarkMatrixP1 ((beliefUpdate benchmarkMatrixP1)^[n] initialOpBelief) =
        73 / 80 * p1TotalWeight (n + 1) / p1TotalWeight n := by
  induction n with
  | zero =>
    have hw0 : p1TotalWeight 0 = 26 := by norm_num [p1TotalWeight, p1X, p1Y]
    have hw1 : p1TotalWeight 1 = 2080 / 73 := by norm_num [p1TotalWeight, p1X, p1Y]
    refine ⟨fun S ↦ ?_, ?_⟩
    · cases S <;> norm_num [p1Weight, p1X, p1Y, hw0]
    · simp only [Function.iterate_zero, id_eq,
        probNR_eq isDegradationMatrix_benchmarkMatrixP1, hw0, hw1,
        initialOpBelief_N, initialOpBelief_V, initialOpBelief_O,
        p1_entry_NN, p1_entry_NV, p1_entry_NO, p1_entry_VV, p1_entry_VO, p1_entry_OO]
      norm_num
  | succ n ih =>
    rcases ih with ⟨hb, hnr⟩
    have hWn : p1TotalWeight n ≠ 0 := ne_of_gt (p1TotalWeight_pos n)
    have hWn1 : p1TotalWeight (n + 1) ≠ 0 := ne_of_gt (p1TotalWeight_pos (n + 1))
    have hb1 : ∀ S : OpState,
        ((beliefUpdate benchmarkMatrixP1)^[n + 1] initialOpBelief) S =
          p1Weight (n + 1) S / p1TotalWeight (n + 1) := by
      intro S
      rw [Function.iterate_succ_apply']
      cases S with
      | N =>
        rw [beliefUpdate_N isDegradationMatrix_benchmarkMatrixP1, hb .N, hnr, p1_entry_NN]
        dsimp only [p1Weight]
        field_simp [hWn, hWn1]
      | V =>
        rw [beliefUpdate_V isDegradationMatrix_benchmarkMatrixP1, hb .N, hb .V, hnr,
          p1_entry_NV, p1_entry_VV]
        dsimp only [p1Weight]
        rw [p1X_succ]
        field_simp [hWn, hWn1]
        ring
      | O =>
        rw [beliefUpdate_O, hb .N, hb .V, hb .O, hnr, p1_entry_NO, p1_entry_VO, p1_entry_OO]
        dsimp only [p1Weight]
        rw [p1X_succ, p1Y_succ]
        field_simp [hWn, hWn1]
        ring
    refine ⟨hb1, ?_⟩
    rw [probNR_eq isDegradationMatrix_benchmarkMatrixP1, hb1 .N, hb1 .V, hb1 .O,
      p1_entry_NO, p1_entry_NV, p1_entry_NN, p1_entry_VO, p1_entry_VV, p1_entry_OO]
    dsimp only [p1Weight]
    unfold p1TotalWeight
    rw [p1X_succ (n + 1), p1Y_succ (n + 1)]
    field_simp [hWn1]
    ring

private lemma p1_obsProbNR_succ_eq (t : ℕ) :
    obsProbNR benchmarkMatrixP1 initialOpBelief (t + 1) =
      73 / 80 * p1TotalWeight (t - 1 + 1) / p1TotalWeight (t - 1) := by
  rw [obsProbNR_succ, beliefAt_def]
  exact (p1_iterate_beliefUpdate_and_probNR (t - 1)).2

/-- Closed-form survival probability along $P^1(ni)$ from $b^1 = (1, 0, 0)$:
$\mathrm{survivalProb}(P^1, b^1, k) = \frac{1}{26}\left(70 (73/80)^k - 65 (66/80)^k +
21 (60/80)^k\right)$. -/
theorem survivalProb_benchmarkMatrixP1_eq (k : ℕ) :
    survivalProb benchmarkMatrixP1 initialOpBelief k =
      (70 * (73 / 80 : ℝ) ^ k - 65 * (66 / 80 : ℝ) ^ k + 21 * (60 / 80 : ℝ) ^ k) / 26 := by
  suffices h : survivalProb benchmarkMatrixP1 initialOpBelief k =
      (73 / 80 : ℝ) ^ k * p1TotalWeight k / 26 by
    rw [h]
    unfold p1TotalWeight p1X p1Y
    have h66 : (73 / 80 : ℝ) ^ k * (66 / 73 : ℝ) ^ k = (33 / 40 : ℝ) ^ k := by
      rw [← mul_pow]; norm_num
    have h60 : (73 / 80 : ℝ) ^ k * (60 / 73 : ℝ) ^ k = (3 / 4 : ℝ) ^ k := by
      rw [← mul_pow]; norm_num
    have h66' : (66 / 80 : ℝ) ^ k = (33 / 40 : ℝ) ^ k := by norm_num
    have h60' : (60 / 80 : ℝ) ^ k = (3 / 4 : ℝ) ^ k := by norm_num
    rw [h66', h60']
    linear_combination -5 / 2 * h66 + 21 / 26 * h60
  induction k with
  | zero => norm_num [p1TotalWeight, p1X, p1Y]
  | succ k ih =>
    have hWk : p1TotalWeight k ≠ 0 := ne_of_gt (p1TotalWeight_pos k)
    have hidx : k + 1 - 1 = k := rfl
    rw [survivalProb_succ, ih, p1_obsProbNR_succ_eq (k + 1), hidx, pow_succ]
    field_simp [hWk]

/-- Infinite-series identity connecting the POMDP survival probabilities of `ConditionalPlans.lean`
to the ETD hitting-time solution $\mu_N = 138/7$ on $P^1(ni)$:
$\sum_{k=0}^\infty \mathrm{survivalProb}(P^1, b^1, k) = \mu_N$. -/
theorem hasSum_survivalProb_benchmarkMatrixP1 :
    HasSum (survivalProb benchmarkMatrixP1 initialOpBelief)
      (expectedDisruptionTime benchmarkMatrixP1 .N) := by
  have hgeom73 := hasSum_geometric_of_lt_one (r := (73 / 80 : ℝ)) (by norm_num) (by norm_num)
  have hgeom66 := hasSum_geometric_of_lt_one (r := (66 / 80 : ℝ)) (by norm_num) (by norm_num)
  have hgeom60 := hasSum_geometric_of_lt_one (r := (60 / 80 : ℝ)) (by norm_num) (by norm_num)
  have hcomb := ((hgeom73.mul_left (70 / 26 : ℝ)).sub
    (hgeom66.mul_left (65 / 26 : ℝ))).add (hgeom60.mul_left (21 / 26 : ℝ))
  rw [expectedDisruptionTime_benchmarkMatrixP1.2.2]
  refine (hcomb.congr_fun fun k ↦ ?_).trans_eq (by norm_num)
  rw [survivalProb_benchmarkMatrixP1_eq k]
  ring

/-! ### Global verification of Section 4 and Section 5 hypotheses on $P^1(ni)$ -/

private lemma monotoneOn_Ici_of_step {f : ℕ → ℝ} {k : ℕ}
    (hstep : ∀ s, k ≤ s → f s ≤ f (s + 1)) : MonotoneOn f (Set.Ici k) := by
  intro a ha b hb hab
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hab
  clear hb hab
  induction m with
  | zero => simp
  | succ m ih => exact ih.trans (hstep (a + m) (le_trans ha (Nat.le_add_right a m)))

private lemma antitoneOn_Ici_of_step {f : ℕ → ℝ} {k : ℕ}
    (hstep : ∀ s, k ≤ s → f (s + 1) ≤ f s) : AntitoneOn f (Set.Ici k) := by
  intro a ha b hb hab
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hab
  clear hb hab
  induction m with
  | zero => simp
  | succ m ih => exact (hstep (a + m) (le_trans ha (Nat.le_add_right a m))).trans ih

private lemma p1_probDR_eq (n : ℕ) :
    probDR benchmarkMatrixP1 ((beliefUpdate benchmarkMatrixP1)^[n] initialOpBelief) =
      (108 / 25 - 1599 / 200 * p1X n + 147 / 40 * p1Y n) / p1TotalWeight n := by
  have hb := (p1_iterate_beliefUpdate_and_probNR n).1
  have hWn : p1TotalWeight n ≠ 0 := ne_of_gt (p1TotalWeight_pos n)
  rw [probDR_eq, hb .N, hb .V, hb .O]
  norm_num [benchmarkMatrixP1_apply, p1Weight]
  field_simp [hWn]; ring

private lemma p1_probCR_eq (n : ℕ) :
    probCR benchmarkMatrixP1 ((beliefUpdate benchmarkMatrixP1)^[n] initialOpBelief) =
      (361 / 200 - 169 / 50 * p1X n + 63 / 40 * p1Y n) / p1TotalWeight n := by
  have hb := (p1_iterate_beliefUpdate_and_probNR n).1
  have hWn : p1TotalWeight n ≠ 0 := ne_of_gt (p1TotalWeight_pos n)
  rw [probCR_eq, hb .N, hb .V, hb .O]
  norm_num [benchmarkMatrixP1_apply, p1Weight]
  field_simp [hWn]; ring

private lemma p1_probCRGivenI_eq (n : ℕ) :
    probCRGivenI benchmarkPIC ((beliefUpdate benchmarkMatrixP1)^[n] initialOpBelief) =
      (129 / 5 - 234 / 5 * p1X n + 21 * p1Y n) / p1TotalWeight n := by
  have hb := (p1_iterate_beliefUpdate_and_probNR n).1
  have hWn : p1TotalWeight n ≠ 0 := ne_of_gt (p1TotalWeight_pos n)
  rw [probCRGivenI_eq, hb .N, hb .V, hb .O]
  norm_num [benchmarkPIC_def, p1Weight]
  field_simp [hWn]; ring

private lemma p1Y_le_ratio_p1X {k n : ℕ} (hkn : k ≤ n) :
    p1Y n ≤ (10 / 11 : ℝ) ^ k * p1X n := by
  have hprod : p1Y n = (10 / 11 : ℝ) ^ n * p1X n := by
    unfold p1Y p1X
    rw [← mul_pow]
    congr 1; norm_num
  rw [hprod]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) hkn) (le_of_lt (p1X_pos n))

/-- Strict positivity $P[(nr)]^s > 0$ for every $s \in \mathbb{N}$ along $P^1(ni)$. -/
theorem benchmarkP1_obsProbNR_pos (s : ℕ) :
    0 < obsProbNR benchmarkMatrixP1 initialOpBelief s := by
  rw [obsProbNR_def, beliefAt_def, (p1_iterate_beliefUpdate_and_probNR (s - 1 - 1)).2]
  exact div_pos (mul_pos (by norm_num) (p1TotalWeight_pos _)) (p1TotalWeight_pos _)

/-- Global monotonicity of $(P[(dr)]^s)_{s \ge 2}$ on $P^1(ni)$ from $b^1 = (1, 0, 0)$. -/
theorem benchmarkP1_monotoneOn_obsProbDR :
    MonotoneOn (obsProbDR benchmarkMatrixP1 initialOpBelief) (Set.Ici 2) := by
  refine monotoneOn_Ici_of_step fun s hs ↦ ?_
  obtain ⟨n, rfl⟩ : ∃ n, s = n + 2 := ⟨s - 2, by omega⟩
  change probDR benchmarkMatrixP1 ((beliefUpdate benchmarkMatrixP1)^[n] initialOpBelief) ≤
    probDR benchmarkMatrixP1 ((beliefUpdate benchmarkMatrixP1)^[n + 1] initialOpBelief)
  rw [p1_probDR_eq n, p1_probDR_eq (n + 1), div_le_div_iff₀ (p1TotalWeight_pos n)
    (p1TotalWeight_pos (n + 1))]
  have hpoly :
      (108 / 25 - 1599 / 200 * p1X (n + 1) + 147 / 40 * p1Y (n + 1)) * p1TotalWeight n -
        (108 / 25 - 1599 / 200 * p1X n + 147 / 40 * p1Y n) * p1TotalWeight (n + 1) =
      3549 / 7300 * (12 * p1X n * p1Y n + 55 * p1X n - 61 * p1Y n) := by
    unfold p1TotalWeight; rw [p1X_succ, p1Y_succ]; ring
  suffices hnn : 0 ≤ 12 * p1X n * p1Y n + 55 * p1X n - 61 * p1Y n by linarith
  rcases lt_or_ge n 2 with hn | hn
  · interval_cases n <;> norm_num [p1X, p1Y]
  · have hy := p1Y_le_ratio_p1X hn
    have hxy : 0 ≤ p1X n * p1Y n := mul_nonneg (le_of_lt (p1X_pos n)) (le_of_lt (p1Y_pos n))
    have hx : 0 < p1X n := p1X_pos n
    norm_num at hy
    linarith

/-- Global monotonicity of $(P[(cr)]^s)_{s \ge 2}$ on $P^1(ni)$ from $b^1 = (1, 0, 0)$. -/
theorem benchmarkP1_monotoneOn_obsProbCR :
    MonotoneOn (obsProbCR benchmarkMatrixP1 initialOpBelief) (Set.Ici 2) := by
  refine monotoneOn_Ici_of_step fun s hs ↦ ?_
  obtain ⟨n, rfl⟩ : ∃ n, s = n + 2 := ⟨s - 2, by omega⟩
  change probCR benchmarkMatrixP1 ((beliefUpdate benchmarkMatrixP1)^[n] initialOpBelief) ≤
    probCR benchmarkMatrixP1 ((beliefUpdate benchmarkMatrixP1)^[n + 1] initialOpBelief)
  rw [p1_probCR_eq n, p1_probCR_eq (n + 1), div_le_div_iff₀ (p1TotalWeight_pos n)
    (p1TotalWeight_pos (n + 1))]
  have hpoly :
      (361 / 200 - 169 / 50 * p1X (n + 1) + 63 / 40 * p1Y (n + 1)) * p1TotalWeight n -
        (361 / 200 - 169 / 50 * p1X n + 63 / 40 * p1Y n) * p1TotalWeight (n + 1) =
      91 / 14600 * (414 * p1X n * p1Y n + 1835 * p1X n - 2067 * p1Y n) := by
    unfold p1TotalWeight; rw [p1X_succ, p1Y_succ]; ring
  suffices hnn : 0 ≤ 414 * p1X n * p1Y n + 1835 * p1X n - 2067 * p1Y n by linarith
  rcases lt_or_ge n 2 with hn | hn
  · interval_cases n <;> norm_num [p1X, p1Y]
  · have hy := p1Y_le_ratio_p1X hn
    have hxy : 0 ≤ p1X n * p1Y n := mul_nonneg (le_of_lt (p1X_pos n)) (le_of_lt (p1Y_pos n))
    have hx : 0 < p1X n := p1X_pos n
    norm_num at hy
    linarith

/-- Global antitonicity of $(P[(nr)]^s)_{s \ge 2}$ on $P^1(ni)$ from $b^1 = (1, 0, 0)$. -/
theorem benchmarkP1_antitoneOn_obsProbNR :
    AntitoneOn (obsProbNR benchmarkMatrixP1 initialOpBelief) (Set.Ici 2) :=
  antitoneOn_obsProbNR_of_monotoneOn isDegradationMatrix_benchmarkMatrixP1
    isProbDist_initialOpBelief (fun s _ ↦ benchmarkP1_obsProbNR_pos s)
    benchmarkP1_monotoneOn_obsProbDR benchmarkP1_monotoneOn_obsProbCR

/-- Global monotonicity of $(P[(cr)|(i)]^s)_{s \ge 1}$ on $P^1(ni)$ and `benchmarkPIC`. -/
theorem benchmarkP1_monotoneOn_obsProbCRGivenI :
    MonotoneOn (obsProbCRGivenI benchmarkMatrixP1 benchmarkPIC initialOpBelief) (Set.Ici 1) := by
  refine monotoneOn_Ici_of_step fun s hs ↦ ?_
  obtain ⟨n, rfl⟩ : ∃ n, s = n + 1 := ⟨s - 1, by omega⟩
  change probCRGivenI benchmarkPIC ((beliefUpdate benchmarkMatrixP1)^[n] initialOpBelief) ≤
    probCRGivenI benchmarkPIC ((beliefUpdate benchmarkMatrixP1)^[n + 1] initialOpBelief)
  rw [p1_probCRGivenI_eq n, p1_probCRGivenI_eq (n + 1), div_le_div_iff₀ (p1TotalWeight_pos n)
    (p1TotalWeight_pos (n + 1))]
  have hpoly :
      (129 / 5 - 234 / 5 * p1X (n + 1) + 21 * p1Y (n + 1)) * p1TotalWeight n -
        (129 / 5 - 234 / 5 * p1X n + 21 * p1Y n) * p1TotalWeight (n + 1) =
      273 / 365 * (42 * p1X n * p1Y n + 205 * p1X n - 221 * p1Y n) := by
    unfold p1TotalWeight; rw [p1X_succ, p1Y_succ]; ring
  suffices hnn : 0 ≤ 42 * p1X n * p1Y n + 205 * p1X n - 221 * p1Y n by linarith
  rcases eq_or_ne n 0 with rfl | hn
  · norm_num [p1X, p1Y]
  · have hy := p1Y_le_ratio_p1X (Nat.one_le_iff_ne_zero.mpr hn)
    have hxy : 0 ≤ p1X n * p1Y n := mul_nonneg (le_of_lt (p1X_pos n)) (le_of_lt (p1Y_pos n))
    have hx : 0 < p1X n := p1X_pos n
    norm_num at hy
    linarith

/-- Global monotonicity of $(P[(nr)]^s P[(cr)|(i)]^s)_{s \ge 2}$ on $P^1(ni)$ and `benchmarkPIC`. -/
theorem benchmarkP1_monotoneOn_obsProbNR_mul_obsProbCRGivenI :
    MonotoneOn
      (fun s ↦ obsProbNR benchmarkMatrixP1 initialOpBelief s *
        obsProbCRGivenI benchmarkMatrixP1 benchmarkPIC initialOpBelief s) (Set.Ici 2) := by
  refine monotoneOn_Ici_of_step fun s hs ↦ ?_
  obtain ⟨n, rfl⟩ : ∃ n, s = n + 2 := ⟨s - 2, by omega⟩
  have hprod : ∀ m : ℕ,
      obsProbNR benchmarkMatrixP1 initialOpBelief (m + 2) *
          obsProbCRGivenI benchmarkMatrixP1 benchmarkPIC initialOpBelief (m + 2) =
        73 / 80 * (129 / 5 - 234 / 5 * p1X (m + 1) + 21 * p1Y (m + 1)) / p1TotalWeight m := by
    intro m
    have hWm1 : p1TotalWeight (m + 1) ≠ 0 := ne_of_gt (p1TotalWeight_pos (m + 1))
    have hWm : p1TotalWeight m ≠ 0 := ne_of_gt (p1TotalWeight_pos m)
    change probNR benchmarkMatrixP1 ((beliefUpdate benchmarkMatrixP1)^[m] initialOpBelief) *
        probCRGivenI benchmarkPIC ((beliefUpdate benchmarkMatrixP1)^[m + 1] initialOpBelief) = _
    rw [(p1_iterate_beliefUpdate_and_probNR m).2, p1_probCRGivenI_eq (m + 1)]
    field_simp [hWm1, hWm]
  rw [hprod n, hprod (n + 1), div_le_div_iff₀ (p1TotalWeight_pos n) (p1TotalWeight_pos (n + 1))]
  have hpoly :
      73 / 80 * (129 / 5 - 234 / 5 * p1X (n + 2) + 21 * p1Y (n + 2)) * p1TotalWeight n -
        73 / 80 * (129 / 5 - 234 / 5 * p1X (n + 1) + 21 * p1Y (n + 1)) * p1TotalWeight (n + 1) =
      3549 / 29200 * (144 * p1X n * p1Y n + 925 * p1X n - 891 * p1Y n) := by
    unfold p1TotalWeight
    rw [p1X_succ (n + 1), p1Y_succ (n + 1), p1X_succ n, p1Y_succ n]
    ring
  have hxy : 0 ≤ p1X n * p1Y n := mul_nonneg (le_of_lt (p1X_pos n)) (le_of_lt (p1Y_pos n))
  have hyx : p1Y n ≤ p1X n := p1Y_le_p1X n
  have hx : 0 < p1X n := p1X_pos n
  linarith

private lemma benchmarkP1_rate_cond_d14 (s : ℕ) (hs : 1 ≤ s) :
    obsProbCRGivenI benchmarkMatrixP1 benchmarkPIC initialOpBelief (s + 1) -
        obsProbCRGivenI benchmarkMatrixP1 benchmarkPIC initialOpBelief s ≤
      14 * (obsProbDR benchmarkMatrixP1 initialOpBelief (s + 2) -
          obsProbDR benchmarkMatrixP1 initialOpBelief (s + 1)) +
        5 * (obsProbCR benchmarkMatrixP1 initialOpBelief (s + 2) -
          obsProbCR benchmarkMatrixP1 initialOpBelief (s + 1)) := by
  obtain ⟨n, rfl⟩ : ∃ n, s = n + 1 := ⟨s - 1, by omega⟩
  clear hs
  change probCRGivenI benchmarkPIC ((beliefUpdate benchmarkMatrixP1)^[n + 1] initialOpBelief) -
      probCRGivenI benchmarkPIC ((beliefUpdate benchmarkMatrixP1)^[n] initialOpBelief) ≤
    14 * (probDR benchmarkMatrixP1 ((beliefUpdate benchmarkMatrixP1)^[n + 1] initialOpBelief) -
        probDR benchmarkMatrixP1 ((beliefUpdate benchmarkMatrixP1)^[n] initialOpBelief)) +
      5 * (probCR benchmarkMatrixP1 ((beliefUpdate benchmarkMatrixP1)^[n + 1] initialOpBelief) -
        probCR benchmarkMatrixP1 ((beliefUpdate benchmarkMatrixP1)^[n] initialOpBelief))
  rw [p1_probCRGivenI_eq (n + 1), p1_probCRGivenI_eq n,
    p1_probDR_eq (n + 1), p1_probDR_eq n, p1_probCR_eq (n + 1), p1_probCR_eq n]
  have hWn : 0 < p1TotalWeight n := p1TotalWeight_pos n
  have hWn1 : 0 < p1TotalWeight (n + 1) := p1TotalWeight_pos (n + 1)
  have hprod_pos : 0 < p1TotalWeight n * p1TotalWeight (n + 1) := mul_pos hWn hWn1
  have hquot :
      14 * ((108 / 25 - 1599 / 200 * p1X (n + 1) + 147 / 40 * p1Y (n + 1)) / p1TotalWeight (n + 1) -
          (108 / 25 - 1599 / 200 * p1X n + 147 / 40 * p1Y n) / p1TotalWeight n) +
        5 * ((361 / 200 - 169 / 50 * p1X (n + 1) + 63 / 40 * p1Y (n + 1)) / p1TotalWeight (n + 1) -
          (361 / 200 - 169 / 50 * p1X n + 63 / 40 * p1Y n) / p1TotalWeight n) -
        ((129 / 5 - 234 / 5 * p1X (n + 1) + 21 * p1Y (n + 1)) / p1TotalWeight (n + 1) -
          (129 / 5 - 234 / 5 * p1X n + 21 * p1Y n) / p1TotalWeight n) =
      (91 / 14600 * (10134 * p1X n * p1Y n + 44635 * p1X n - 50427 * p1Y n)) /
        (p1TotalWeight n * p1TotalWeight (n + 1)) := by
    have hne0 : p1TotalWeight n ≠ 0 := ne_of_gt hWn
    have hne1 : p1TotalWeight (n + 1) ≠ 0 := ne_of_gt hWn1
    field_simp [hne0, hne1]
    unfold p1TotalWeight
    rw [p1X_succ, p1Y_succ]
    ring
  suffices hnum : 0 ≤ 10134 * p1X n * p1Y n + 44635 * p1X n - 50427 * p1Y n by
    have hdiv : 0 ≤ (91 / 14600 * (10134 * p1X n * p1Y n + 44635 * p1X n - 50427 * p1Y n)) /
        (p1TotalWeight n * p1TotalWeight (n + 1)) :=
      div_nonneg (mul_nonneg (by norm_num) hnum) (le_of_lt hprod_pos)
    linarith
  rcases lt_or_ge n 2 with hn | hn
  · interval_cases n <;> norm_num [p1X, p1Y]
  · have hy := p1Y_le_ratio_p1X hn
    have hxy : 0 ≤ p1X n * p1Y n := mul_nonneg (le_of_lt (p1X_pos n)) (le_of_lt (p1Y_pos n))
    have hx : 0 < p1X n := p1X_pos n
    norm_num at hy
    linarith

/-- Global verification of the repaired aligned Section 5 rate-increment condition on $P^1(ni)$ and
`benchmarkPIC` ($\tilde{c} = 1, c = 5$) for every penalty $d \ge 14$ and every period $s \ge 1$. -/
theorem benchmarkP1_repaired_rate_cond {d : ℝ} (hd : 14 ≤ d) {s : ℕ} (hs : 1 ≤ s) :
    1 * (obsProbCRGivenI benchmarkMatrixP1 benchmarkPIC initialOpBelief (s + 1) -
        obsProbCRGivenI benchmarkMatrixP1 benchmarkPIC initialOpBelief s) ≤
      d * (obsProbDR benchmarkMatrixP1 initialOpBelief (s + 2) -
          obsProbDR benchmarkMatrixP1 initialOpBelief (s + 1)) +
        5 * (obsProbCR benchmarkMatrixP1 initialOpBelief (s + 2) -
          obsProbCR benchmarkMatrixP1 initialOpBelief (s + 1)) := by
  have hd14 := benchmarkP1_rate_cond_d14 s hs
  have hdr_nn :
      0 ≤ obsProbDR benchmarkMatrixP1 initialOpBelief (s + 2) -
        obsProbDR benchmarkMatrixP1 initialOpBelief (s + 1) := by
    have hmono := benchmarkP1_monotoneOn_obsProbDR
      (by change 2 ≤ s + 1; omega) (by change 2 ≤ s + 2; omega) (by omega)
    linarith
  have hmul :
      14 * (obsProbDR benchmarkMatrixP1 initialOpBelief (s + 2) -
          obsProbDR benchmarkMatrixP1 initialOpBelief (s + 1)) ≤
        d * (obsProbDR benchmarkMatrixP1 initialOpBelief (s + 2) -
          obsProbDR benchmarkMatrixP1 initialOpBelief (s + 1)) :=
    mul_le_mul_of_nonneg_right hd hdr_nn
  linarith

/-! ### Stopping-time and global-optimality characterizations for Table 1 -/

/-- One-step recursive factorization of adjacent inspection-outcome value differences. -/
lemma outcomeValueRec_succ_sub_succ (P : Matrix FacilityState FacilityState ℝ) (pIC : OpState → ℝ)
    (d c cTilde : ℝ) (b : OpState → ℝ) (j : ℕ) :
    outcomeValueRec P pIC d c cTilde b (j + 2) - outcomeValueRec P pIC d c cTilde b (j + 1) =
      probNR P b *
        (outcomeValueRec P pIC d c cTilde (beliefUpdate P b) (j + 1) -
          outcomeValueRec P pIC d c cTilde (beliefUpdate P b) j) := by
  rw [outcomeValueRec_succ P pIC d c cTilde b (j + 1),
    outcomeValueRec_succ P pIC d c cTilde b j]
  ring

/-- General period-$t$ survival-product identity for `outcomeValueRec`. -/
theorem outcomeValueRec_beliefAt_succ_sub (P : Matrix FacilityState FacilityState ℝ)
    (pIC : OpState → ℝ) (d c cTilde : ℝ) (b₁ : OpState → ℝ) {t : ℕ} (ht : 1 ≤ t) (j : ℕ) :
    outcomeValueRec P pIC d c cTilde (beliefAt P b₁ t) (j + 1) -
        outcomeValueRec P pIC d c cTilde (beliefAt P b₁ t) j =
      (∏ k ∈ Finset.range j, obsProbNR P b₁ (t + 1 + k)) *
        outcomeSSMScore P pIC d c cTilde (beliefAt P b₁ (t + j)) := by
  induction j generalizing t with
  | zero =>
    simp [outcomeSSMScore_def]
  | succ j ih =>
    rw [outcomeValueRec_succ_sub_succ, ← obsProbNR_succ, ← beliefAt_succ P b₁ ht,
      ih (t := t + 1) (by omega), Finset.prod_range_succ', mul_comm (_ : ℝ) (obsProbNR P b₁ _)]
    have hidx : t + 1 + j = t + (j + 1) := by omega
    have hprod :
        (∏ k ∈ Finset.range j, obsProbNR P b₁ (t + 1 + (k + 1))) =
          ∏ k ∈ Finset.range j, obsProbNR P b₁ (t + 1 + 1 + k) :=
      Finset.prod_congr rfl fun k _ ↦ by ring_nf
    rw [hprod, hidx]
    ring

/-- Survival-product telescoping identity from $t = 1$ for `outcomeValueRec`. -/
theorem outcomeValueRec_succ_sub (P : Matrix FacilityState FacilityState ℝ) (pIC : OpState → ℝ)
    (d c cTilde : ℝ) (b₁ : OpState → ℝ) (j : ℕ) :
    outcomeValueRec P pIC d c cTilde b₁ (j + 1) - outcomeValueRec P pIC d c cTilde b₁ j =
      survivalProb P b₁ j * outcomeSSMScore P pIC d c cTilde (beliefAt P b₁ (j + 1)) := by
  have h := outcomeValueRec_beliefAt_succ_sub P pIC d c cTilde b₁ (t := 1) le_rfl j
  rw [beliefAt_one] at h
  have hidx : 1 + j = j + 1 := Nat.add_comm 1 j
  have hprod :
      (∏ k ∈ Finset.range j, obsProbNR P b₁ (1 + 1 + k)) = survivalProb P b₁ j :=
    Finset.prod_congr rfl fun k _ ↦ by
      have hk : 1 + 1 + k = k + 2 := by omega
      rw [hk]
  rw [hidx, hprod] at h
  exact h

/-- Complete characterization of a recommended base-model inspection period $t_V \ge 2$ on
`benchmarkMatrixP1` ($c = 5$, $b^1 = (1, 0, 0)$):
1. Waiting one period strictly dominates inspecting immediately at every period $1 \le t < t_V$;
2. Inspecting immediately strictly dominates waiting one period at every period $t \ge t_V$;
3. Waiting $t_V - 1$ operating periods (inspecting at period $t_V$) is the strict unique global
   maximizer of `horizonBaseValue` over all admissible conditional plans $0 \le j \le T - 1$ for
   every horizon $T \ge t_V$; and
4. Penalty pair $(d, 5)$ lies inside `InSensitivityPolytope benchmarkMatrixP1 (t_V - 1) d 5`. -/
def IsRecommendedBaseTime (d : ℝ) (tV : ℕ) : Prop :=
  2 ≤ tV ∧
    (∀ t, 1 ≤ t → t < tV →
      0 < baseSSMScore benchmarkMatrixP1 d 5 (beliefAt benchmarkMatrixP1 initialOpBelief t)) ∧
    (∀ t, tV ≤ t →
      baseSSMScore benchmarkMatrixP1 d 5 (beliefAt benchmarkMatrixP1 initialOpBelief t) < 0) ∧
    (∀ T, tV ≤ T → ∀ j ≤ T - 1, j ≠ tV - 1 →
      horizonBaseValue benchmarkMatrixP1 d 5 T 1 initialOpBelief j <
        horizonBaseValue benchmarkMatrixP1 d 5 T 1 initialOpBelief (tV - 1)) ∧
    InSensitivityPolytope benchmarkMatrixP1 (tV - 1) d 5

@[simp, grind =]
lemma isRecommendedBaseTime_iff {d : ℝ} {tV : ℕ} :
    IsRecommendedBaseTime d tV ↔
      2 ≤ tV ∧
        (∀ t, 1 ≤ t → t < tV →
          0 < baseSSMScore benchmarkMatrixP1 d 5 (beliefAt benchmarkMatrixP1 initialOpBelief t)) ∧
        (∀ t, tV ≤ t →
          baseSSMScore benchmarkMatrixP1 d 5 (beliefAt benchmarkMatrixP1 initialOpBelief t) < 0) ∧
        (∀ T, tV ≤ T → ∀ j ≤ T - 1, j ≠ tV - 1 →
          horizonBaseValue benchmarkMatrixP1 d 5 T 1 initialOpBelief j <
            horizonBaseValue benchmarkMatrixP1 d 5 T 1 initialOpBelief (tV - 1)) ∧
        InSensitivityPolytope benchmarkMatrixP1 (tV - 1) d 5 := by rfl

/-- Complete characterization of a recommended inspection-outcome period $t_{VC} \ge 2$ on
`benchmarkMatrixP1` and `benchmarkPIC` ($c = 5, \tilde{c} = 1$, $b^1 = (1, 0, 0)$):
1. Waiting one period strictly dominates inspecting immediately at every period $1 \le t < t_{VC}$;
2. Inspecting immediately strictly dominates waiting one period at every period $t \ge t_{VC}$; and
3. Waiting $t_{VC} - 1$ operating periods (inspecting at period $t_{VC}$) is the strict unique
   global maximizer of `horizonOutcomeValue` over all admissible conditional plans
   $0 \le j \le T - 1$ for every horizon $T \ge t_{VC}$. -/
def IsRecommendedOutcomeTime (d : ℝ) (tVC : ℕ) : Prop :=
  2 ≤ tVC ∧
    (∀ t, 1 ≤ t → t < tVC →
      0 < outcomeSSMScore benchmarkMatrixP1 benchmarkPIC d 5 1
        (beliefAt benchmarkMatrixP1 initialOpBelief t)) ∧
    (∀ t, tVC ≤ t →
      outcomeSSMScore benchmarkMatrixP1 benchmarkPIC d 5 1
        (beliefAt benchmarkMatrixP1 initialOpBelief t) < 0) ∧
    (∀ T, tVC ≤ T → ∀ j ≤ T - 1, j ≠ tVC - 1 →
      horizonOutcomeValue benchmarkMatrixP1 benchmarkPIC d 5 1 T 1 initialOpBelief j <
        horizonOutcomeValue benchmarkMatrixP1 benchmarkPIC d 5 1 T 1 initialOpBelief (tVC - 1))

@[simp, grind =]
lemma isRecommendedOutcomeTime_iff {d : ℝ} {tVC : ℕ} :
    IsRecommendedOutcomeTime d tVC ↔
      2 ≤ tVC ∧
        (∀ t, 1 ≤ t → t < tVC →
          0 < outcomeSSMScore benchmarkMatrixP1 benchmarkPIC d 5 1
            (beliefAt benchmarkMatrixP1 initialOpBelief t)) ∧
        (∀ t, tVC ≤ t →
          outcomeSSMScore benchmarkMatrixP1 benchmarkPIC d 5 1
            (beliefAt benchmarkMatrixP1 initialOpBelief t) < 0) ∧
        (∀ T, tVC ≤ T → ∀ j ≤ T - 1, j ≠ tVC - 1 →
          horizonOutcomeValue benchmarkMatrixP1 benchmarkPIC d 5 1 T 1 initialOpBelief j <
            horizonOutcomeValue benchmarkMatrixP1 benchmarkPIC d 5 1 T 1 initialOpBelief
              (tVC - 1)) := by rfl

private lemma strict_unimodal_of_antitone_diff {V S : ℕ → ℝ} {W : ℕ → ℝ}
    (hW : ∀ j, 0 < W j)
    (hstep : ∀ j, V (j + 1) - V j = W j * S (j + 1))
    (hanti : AntitoneOn S (Set.Ici 1))
    {m : ℕ} (hm : 1 ≤ m) (hpos : 0 < S m) (hneg : S (m + 1) < 0) :
    (∀ t, 1 ≤ t → t < m + 1 → 0 < S t) ∧
      (∀ t, m + 1 ≤ t → S t < 0) ∧
      (∀ j, j ≠ m → V j < V m) := by
  have hS_pos : ∀ t, 1 ≤ t → t ≤ m → 0 < S t := fun t ht₁ ht₂ ↦
    lt_of_lt_of_le hpos (hanti ht₁ hm ht₂)
  have hS_neg : ∀ t, m + 1 ≤ t → S t < 0 := fun t ht ↦
    lt_of_le_of_lt (hanti (by change 1 ≤ m + 1; omega) (by change 1 ≤ t; omega) ht) hneg
  have hleft : ∀ a b, a < b → b ≤ m → V a < V b := by
    intro a b hab hbm
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hab
    clear hab
    induction k with
    | zero =>
      have hs := hstep a
      have hp := mul_pos (hW a) (hS_pos (a + 1) (by omega) (by omega))
      have hidx : a + 0 + 1 = a + 1 := by omega
      rw [hidx]; linarith
    | succ k ih =>
      have hprev := ih (by omega)
      have hs := hstep (a + k + 1)
      have hp := mul_pos (hW (a + k + 1)) (hS_pos (a + k + 2) (by omega) (by omega))
      have hidx : a + (k + 1) + 1 = a + k + 1 + 1 := by omega
      have hidx2 : a + k + 1 + 1 = a + k + 2 := by omega
      rw [hidx]; rw [hidx2] at hs; linarith
  have hright : ∀ b, m < b → V b < V m := by
    intro b hmb
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hmb
    clear hmb
    induction k with
    | zero =>
      have hs := hstep m
      have hn := mul_neg_of_pos_of_neg (hW m) (hS_neg (m + 1) le_rfl)
      have hidx : m + 0 + 1 = m + 1 := by omega
      rw [hidx]; linarith
    | succ k ih =>
      have hs := hstep (m + k + 1)
      have hn := mul_neg_of_pos_of_neg (hW (m + k + 1)) (hS_neg (m + k + 2) (by omega))
      have hidx : m + (k + 1) + 1 = m + k + 1 + 1 := by omega
      have hidx2 : m + k + 1 + 1 = m + k + 2 := by omega
      rw [hidx]; rw [hidx2] at hs; linarith
  refine ⟨fun t ht₁ ht₂ ↦ hS_pos t ht₁ (by omega), hS_neg, fun j hj ↦ ?_⟩
  rcases lt_trichotomy j m with hlt | rfl | hgt
  · exact hleft j m hlt le_rfl
  · exact absurd rfl hj
  · exact hright j hgt

private lemma isRecommendedBaseTime_of_sign_change {d : ℝ} (hd : 0 ≤ d) {m : ℕ} (hm : 1 ≤ m)
    (hpos : 0 < baseSSMScore benchmarkMatrixP1 d 5
      (beliefAt benchmarkMatrixP1 initialOpBelief m))
    (hneg : baseSSMScore benchmarkMatrixP1 d 5
      (beliefAt benchmarkMatrixP1 initialOpBelief (m + 1)) < 0) :
    IsRecommendedBaseTime d (m + 1) := by
  have hsurv : ∀ j, 0 < survivalProb benchmarkMatrixP1 initialOpBelief j :=
    survivalProb_pos benchmarkMatrixP1 initialOpBelief (fun s _ ↦ benchmarkP1_obsProbNR_pos s)
  have hanti := antitoneOn_baseSSMScore_beliefAt benchmarkMatrixP1 hd (c := 5) (by norm_num)
    initialOpBelief benchmarkP1_monotoneOn_obsProbDR benchmarkP1_monotoneOn_obsProbCR
    benchmarkP1_antitoneOn_obsProbNR
  rcases strict_unimodal_of_antitone_diff hsurv
      (baseValueRec_succ_sub benchmarkMatrixP1 d 5 initialOpBelief)
      hanti hm hpos hneg with ⟨hS_pos, hS_neg, hstrict⟩
  have hsub_idx : m + 1 - 1 = m := rfl
  rw [isRecommendedBaseTime_iff]
  refine ⟨by omega, hS_pos, hS_neg, fun T hT j hj hne ↦ ?_, ?_⟩
  · rw [hsub_idx] at hne ⊢
    rw [horizonBaseValue_def _ _ _ T 1 _ hj, horizonBaseValue_def _ _ _ T 1 _ (by omega)]
    exact hstrict j hne
  · rw [hsub_idx, inSensitivityPolytope_iff_neighbors isDegradationMatrix_benchmarkMatrixP1
      d 5 hm]
    exact ⟨le_of_lt (hstrict (m - 1) (by omega)), le_of_lt (hstrict (m + 1) (by omega))⟩

private lemma isRecommendedOutcomeTime_of_sign_change {d : ℝ} (hd : 14 ≤ d) {m : ℕ} (hm : 1 ≤ m)
    (hpos : 0 < outcomeSSMScore benchmarkMatrixP1 benchmarkPIC d 5 1
      (beliefAt benchmarkMatrixP1 initialOpBelief m))
    (hneg : outcomeSSMScore benchmarkMatrixP1 benchmarkPIC d 5 1
      (beliefAt benchmarkMatrixP1 initialOpBelief (m + 1)) < 0) :
    IsRecommendedOutcomeTime d (m + 1) := by
  have hsurv : ∀ j, 0 < survivalProb benchmarkMatrixP1 initialOpBelief j :=
    survivalProb_pos benchmarkMatrixP1 initialOpBelief (fun s _ ↦ benchmarkP1_obsProbNR_pos s)
  have hanti := antitoneOn_outcomeSSMScore benchmarkMatrixP1 benchmarkPIC d 5 1 initialOpBelief
    (by norm_num) benchmarkP1_antitoneOn_obsProbNR
    benchmarkP1_monotoneOn_obsProbNR_mul_obsProbCRGivenI
    (fun s hs ↦ benchmarkP1_repaired_rate_cond hd hs)
  rcases strict_unimodal_of_antitone_diff hsurv
      (outcomeValueRec_succ_sub benchmarkMatrixP1 benchmarkPIC d 5 1 initialOpBelief)
      hanti hm hpos hneg with ⟨hS_pos, hS_neg, hstrict⟩
  have hsub_idx : m + 1 - 1 = m := rfl
  rw [isRecommendedOutcomeTime_iff]
  refine ⟨by omega, hS_pos, hS_neg, fun T hT j hj hne ↦ ?_⟩
  rw [hsub_idx] at hne ⊢
  rw [horizonOutcomeValue_def _ _ _ _ _ T 1 _ hj,
    horizonOutcomeValue_def _ _ _ _ _ T 1 _ (by omega)]
  exact hstrict j hne

private lemma p1_baseSSMScore_succ_eq (d : ℝ) (n : ℕ) :
    baseSSMScore benchmarkMatrixP1 d 5 (beliefAt benchmarkMatrixP1 initialOpBelief (n + 1)) =
      (1097 / 20 - 108 / 25 * d +
          (1599 / 200 * d - 1469 / 40) * p1X n +
          (63 / 8 - 147 / 40 * d) * p1Y n) / p1TotalWeight n := by
  have hWn : p1TotalWeight n ≠ 0 := ne_of_gt (p1TotalWeight_pos n)
  have hidx : n + 1 - 1 = n := rfl
  rw [baseSSMScore_beliefAt_eq, p1_obsProbNR_succ_eq (n + 1), hidx]
  change 73 / 80 * p1TotalWeight (n + 1) / p1TotalWeight n -
      probDR benchmarkMatrixP1 ((beliefUpdate benchmarkMatrixP1)^[n] initialOpBelief) * d -
      probCR benchmarkMatrixP1 ((beliefUpdate benchmarkMatrixP1)^[n] initialOpBelief) * 5 = _
  rw [p1_probDR_eq n, p1_probCR_eq n]
  unfold p1TotalWeight
  rw [p1X_succ, p1Y_succ]
  field_simp [hWn]; ring

private lemma p1_outcomeSSMScore_succ_eq (d : ℝ) (n : ℕ) :
    outcomeSSMScore benchmarkMatrixP1 benchmarkPIC d 5 1
        (beliefAt benchmarkMatrixP1 initialOpBelief (n + 1)) =
      (22843 / 400 - 108 / 25 * d +
          (1599 / 200 * d - 8983 / 200) * p1X n +
          (105 / 8 - 147 / 40 * d) * p1Y n) / p1TotalWeight n := by
  have hWn : p1TotalWeight n ≠ 0 := ne_of_gt (p1TotalWeight_pos n)
  have hWn1 : p1TotalWeight (n + 1) ≠ 0 := ne_of_gt (p1TotalWeight_pos (n + 1))
  have hidx : n + 1 - 1 = n := rfl
  rw [outcomeSSMScore_def,
    outcomeValueRec_succ_beliefAt benchmarkMatrixP1 benchmarkPIC d 5 1 initialOpBelief
      (by omega) 0,
    outcomeValueRec_zero, outcomeValueRec_zero, p1_obsProbNR_succ_eq (n + 1), hidx]
  change (1 - probDR benchmarkMatrixP1 ((beliefUpdate benchmarkMatrixP1)^[n] initialOpBelief) * d -
        probCR benchmarkMatrixP1 ((beliefUpdate benchmarkMatrixP1)^[n] initialOpBelief) * 5 +
        73 / 80 * p1TotalWeight (n + 1) / p1TotalWeight n *
          (1 - 1 * probCRGivenI benchmarkPIC
            ((beliefUpdate benchmarkMatrixP1)^[n + 1] initialOpBelief))) -
      (1 - 1 * probCRGivenI benchmarkPIC ((beliefUpdate benchmarkMatrixP1)^[n] initialOpBelief)) = _
  rw [p1_probDR_eq n, p1_probCR_eq n, p1_probCRGivenI_eq (n + 1), p1_probCRGivenI_eq n]
  field_simp [hWn, hWn1]
  unfold p1TotalWeight
  rw [p1X_succ, p1Y_succ]
  ring

/-- Verification of row $d = 14$ of Table 1: $t_V = 27$ and $t_{VC} = 31$. -/
theorem table_inspect_p1_d14 :
    IsRecommendedBaseTime 14 27 ∧ IsRecommendedOutcomeTime 14 31 := by
  refine ⟨isRecommendedBaseTime_of_sign_change (by norm_num) (m := 26) (by omega) ?_ ?_,
    isRecommendedOutcomeTime_of_sign_change (by norm_num) (m := 30) (by omega) ?_ ?_⟩
  · rw [p1_baseSSMScore_succ_eq 14 25]
    exact div_pos (by norm_num [p1X, p1Y]) (p1TotalWeight_pos 25)
  · rw [p1_baseSSMScore_succ_eq 14 26]
    exact div_neg_of_neg_of_pos (by norm_num [p1X, p1Y]) (p1TotalWeight_pos 26)
  · rw [p1_outcomeSSMScore_succ_eq 14 29]
    exact div_pos (by norm_num [p1X, p1Y]) (p1TotalWeight_pos 29)
  · rw [p1_outcomeSSMScore_succ_eq 14 30]
    exact div_neg_of_neg_of_pos (by norm_num [p1X, p1Y]) (p1TotalWeight_pos 30)

/-- Verification of row $d = 18$ of Table 1: $t_V = 15$ and $t_{VC} = 16$. -/
theorem table_inspect_p1_d18 :
    IsRecommendedBaseTime 18 15 ∧ IsRecommendedOutcomeTime 18 16 := by
  refine ⟨isRecommendedBaseTime_of_sign_change (by norm_num) (m := 14) (by omega) ?_ ?_,
    isRecommendedOutcomeTime_of_sign_change (by norm_num) (m := 15) (by omega) ?_ ?_⟩
  · rw [p1_baseSSMScore_succ_eq 18 13]
    exact div_pos (by norm_num [p1X, p1Y]) (p1TotalWeight_pos 13)
  · rw [p1_baseSSMScore_succ_eq 18 14]
    exact div_neg_of_neg_of_pos (by norm_num [p1X, p1Y]) (p1TotalWeight_pos 14)
  · rw [p1_outcomeSSMScore_succ_eq 18 14]
    exact div_pos (by norm_num [p1X, p1Y]) (p1TotalWeight_pos 14)
  · rw [p1_outcomeSSMScore_succ_eq 18 15]
    exact div_neg_of_neg_of_pos (by norm_num [p1X, p1Y]) (p1TotalWeight_pos 15)

/-- Verification of row $d = 22$ of Table 1: $t_V = 12$ and $t_{VC} = 12$. -/
theorem table_inspect_p1_d22 :
    IsRecommendedBaseTime 22 12 ∧ IsRecommendedOutcomeTime 22 12 := by
  refine ⟨isRecommendedBaseTime_of_sign_change (by norm_num) (m := 11) (by omega) ?_ ?_,
    isRecommendedOutcomeTime_of_sign_change (by norm_num) (m := 11) (by omega) ?_ ?_⟩
  · rw [p1_baseSSMScore_succ_eq 22 10]
    exact div_pos (by norm_num [p1X, p1Y]) (p1TotalWeight_pos 10)
  · rw [p1_baseSSMScore_succ_eq 22 11]
    exact div_neg_of_neg_of_pos (by norm_num [p1X, p1Y]) (p1TotalWeight_pos 11)
  · rw [p1_outcomeSSMScore_succ_eq 22 10]
    exact div_pos (by norm_num [p1X, p1Y]) (p1TotalWeight_pos 10)
  · rw [p1_outcomeSSMScore_succ_eq 22 11]
    exact div_neg_of_neg_of_pos (by norm_num [p1X, p1Y]) (p1TotalWeight_pos 11)

/-- Verification of row $d = 26$ of Table 1: $t_V = 10$ and $t_{VC} = 10$. -/
theorem table_inspect_p1_d26 :
    IsRecommendedBaseTime 26 10 ∧ IsRecommendedOutcomeTime 26 10 := by
  refine ⟨isRecommendedBaseTime_of_sign_change (by norm_num) (m := 9) (by omega) ?_ ?_,
    isRecommendedOutcomeTime_of_sign_change (by norm_num) (m := 9) (by omega) ?_ ?_⟩
  · rw [p1_baseSSMScore_succ_eq 26 8]
    exact div_pos (by norm_num [p1X, p1Y]) (p1TotalWeight_pos 8)
  · rw [p1_baseSSMScore_succ_eq 26 9]
    exact div_neg_of_neg_of_pos (by norm_num [p1X, p1Y]) (p1TotalWeight_pos 9)
  · rw [p1_outcomeSSMScore_succ_eq 26 8]
    exact div_pos (by norm_num [p1X, p1Y]) (p1TotalWeight_pos 8)
  · rw [p1_outcomeSSMScore_succ_eq 26 9]
    exact div_neg_of_neg_of_pos (by norm_num [p1X, p1Y]) (p1TotalWeight_pos 9)

/-- Verification of row $d = 30$ of Table 1: $t_V = 8$ and $t_{VC} = 8$. -/
theorem table_inspect_p1_d30 :
    IsRecommendedBaseTime 30 8 ∧ IsRecommendedOutcomeTime 30 8 := by
  refine ⟨isRecommendedBaseTime_of_sign_change (by norm_num) (m := 7) (by omega) ?_ ?_,
    isRecommendedOutcomeTime_of_sign_change (by norm_num) (m := 7) (by omega) ?_ ?_⟩
  · rw [p1_baseSSMScore_succ_eq 30 6]
    exact div_pos (by norm_num [p1X, p1Y]) (p1TotalWeight_pos 6)
  · rw [p1_baseSSMScore_succ_eq 30 7]
    exact div_neg_of_neg_of_pos (by norm_num [p1X, p1Y]) (p1TotalWeight_pos 7)
  · rw [p1_outcomeSSMScore_succ_eq 30 6]
    exact div_pos (by norm_num [p1X, p1Y]) (p1TotalWeight_pos 6)
  · rw [p1_outcomeSSMScore_succ_eq 30 7]
    exact div_neg_of_neg_of_pos (by norm_num [p1X, p1Y]) (p1TotalWeight_pos 7)

/-- Complete verification of all recommended inspection periods $(t_V, t_{VC}, t_E)$ in Table 1
for $P^1(ni)$ across $d \in \{14, 18, 22, 26, 30\}$. -/
theorem table_inspect_p1 :
    etdInspectionTime benchmarkMatrixP1 = 19 ∧
      (IsRecommendedBaseTime 14 27 ∧ IsRecommendedOutcomeTime 14 31) ∧
      (IsRecommendedBaseTime 18 15 ∧ IsRecommendedOutcomeTime 18 16) ∧
      (IsRecommendedBaseTime 22 12 ∧ IsRecommendedOutcomeTime 22 12) ∧
      (IsRecommendedBaseTime 26 10 ∧ IsRecommendedOutcomeTime 26 10) ∧
      (IsRecommendedBaseTime 30 8 ∧ IsRecommendedOutcomeTime 30 8) :=
  ⟨etdInspectionTime_benchmarkMatrixP1, table_inspect_p1_d14, table_inspect_p1_d18,
    table_inspect_p1_d22, table_inspect_p1_d26, table_inspect_p1_d30⟩

end Papers.arxiv_2310_15146
