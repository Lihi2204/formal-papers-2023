module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Torsten Hoefler, Thomas Haener, Matthias
   Troyer, "Disentangling Hype from Practicality: On Realistically Achieving Quantum Advantage",
   arXiv:2307.00523, https://arxiv.org/abs/2307.00523. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Defs.Filter

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polynomial Quantum Speedup Crossover and I/O Bottleneck Model

Formalizes the general runtime crossover model and I/O bandwidth bottleneck analysis from
Hoefler, Häner, and Troyer (`arXiv:2307.00523`, *Methods: Determining maximum operation counts
per oracle call* and *Determining I/O bandwidth*, `main.tex:340-365, 430-455`).

## Main definitions

- `Papers.arxiv_2307_00523.classicalTime`, `Papers.arxiv_2307_00523.quantumTime`:
  classical (`T_c = N ^ k * M * t_c`) and quantum (`T_q = N * M * t_q`) runtimes for a
  polynomial `N ^ k` query speedup.
- `Papers.arxiv_2307_00523.crossoverQueries`: the break-even query count
  `(t_q / t_c) ^ (1 / (k - 1))`.
- `Papers.arxiv_2307_00523.maxQueries`: the maximum query count `T_max / (t_q * M)` within
  wall-clock budget `T_max`.
- `Papers.arxiv_2307_00523.maxOracleOps`: the maximum affordable operations per oracle call
  `T_max * (t_c / t_q ^ k) ^ (1 / (k - 1))`.
- `Papers.arxiv_2307_00523.crossoverTime`: the wall-clock runtime at the crossover scale.
- `Papers.arxiv_2307_00523.HasPracticalSpeedup`,
  `Papers.arxiv_2307_00523.HasStrictPracticalSpeedup`: predicates expressing that a quantum
  computation beats the classical runtime within a wall-clock time budget.
- `Papers.arxiv_2307_00523.ioTime`, `Papers.arxiv_2307_00523.quantumIOBandwidth`:
  data-transfer runtime `D / B` and single-gate-per-bit quantum I/O bandwidth `Q_tot / τ_q`.

## Main results

- `hasPracticalSpeedup_iff` (`main.tex:447`): exact equivalence between practical speedup and
  `crossoverQueries t_c t_q k ≤ N ≤ maxQueries T_max t_q M`.
- `exists_practicalSpeedup_iff` (`main.tex:451`): a positive query count `N` achieving practical
  speedup exists if and only if `M ≤ maxOracleOps T_max t_c t_q k`.
- `tendsto_quantumTime_div_classicalTime` (`main.tex:439`): for every `k > 1`, quantum runtime
  is asymptotically negligible relative to classical runtime as `N → ∞`.
- `maxOracleOps_strictMono_exponent`, `crossoverQueries_strictAnti_exponent`: when `t_c < t_q`,
  increasing the speedup exponent `k > 1` strictly increases `maxOracleOps` and strictly
  decreases `crossoverQueries`.
- `maxOracleOps_scale_quantum`, `maxOracleOps_scale_classical`: exact scaling laws under
  hardware improvements (`main.tex:365`) and reduced classical parallelism (`main.tex:430`).
- `io_bottleneck_eliminates_speedup` (`main.tex:340`): classical I/O-bound problems remain
  faster classically for all positive data sizes whenever classical overhead stays below the
  classical-to-quantum I/O bandwidth ratio.
-/

public section

namespace Papers.arxiv_2307_00523

open Filter Topology

/-- Classical runtime `T_c = N ^ k * M * t_c` for an algorithm requiring `N ^ k` oracle calls
of `M` basic operations each, at time `t_c` per classical operation (`main.tex:443`). -/
noncomputable def classicalTime (N M t_c k : ℝ) : ℝ :=
  N ^ k * M * t_c

/-- Quantum runtime `T_q = N * M * t_q` for an algorithm requiring `N` oracle calls of `M`
basic operations each, at time `t_q` per quantum operation (`main.tex:443`). -/
def quantumTime (N M t_q : ℝ) : ℝ :=
  N * M * t_q

/-- Crossover quantum query count `(t_q / t_c) ^ (1 / (k - 1))` at which the polynomial `N ^ k`
speedup overcomes the constant per-operation slowdown `t_q / t_c` (`main.tex:447`). -/
noncomputable def crossoverQueries (t_c t_q k : ℝ) : ℝ :=
  (t_q / t_c) ^ (1 / (k - 1))

/-- Maximum number of quantum oracle queries `T_max / (t_q * M)` executable within a wall-clock
time window `T_max` (`main.tex:447`). -/
noncomputable def maxQueries (T_max t_q M : ℝ) : ℝ :=
  T_max / (t_q * M)

/-- Maximum number of basic operations per oracle call `T_max * (t_c / t_q ^ k) ^ (1 / (k - 1))`
for which a polynomial `N ^ k` speedup can be realized within time `T_max` (`main.tex:451`). -/
noncomputable def maxOracleOps (T_max t_c t_q k : ℝ) : ℝ :=
  T_max * (t_c / t_q ^ k) ^ (1 / (k - 1))

/-- Wall-clock runtime `M * (t_q ^ k / t_c) ^ (1 / (k - 1))` attained at the crossover query
count `N = crossoverQueries t_c t_q k` (`main.tex:342, 363`). -/
noncomputable def crossoverTime (M t_c t_q k : ℝ) : ℝ :=
  M * (t_q ^ k / t_c) ^ (1 / (k - 1))

/-- Practical quantum speedup within wall-clock budget `T_max`: the quantum runtime is at most
the classical runtime and does not exceed `T_max` (`main.tex:445`). -/
def HasPracticalSpeedup (T_max N M t_c t_q k : ℝ) : Prop :=
  quantumTime N M t_q ≤ classicalTime N M t_c k ∧ quantumTime N M t_q ≤ T_max

/-- Strict practical quantum speedup within wall-clock budget `T_max`: the quantum computer is
strictly faster than the classical computer and finishes within `T_max` (`main.tex:445`). -/
def HasStrictPracticalSpeedup (T_max N M t_c t_q k : ℝ) : Prop :=
  quantumTime N M t_q < classicalTime N M t_c k ∧ quantumTime N M t_q ≤ T_max

/-- Time `D / B` required to transfer `D` bits of data at I/O bandwidth `B` (`main.tex:340`). -/
noncomputable def ioTime (D B : ℝ) : ℝ :=
  D / B

/-- Quantum I/O bandwidth `Q_tot / τ_q` assuming all `Q_tot` logical qubits participate in I/O
at one logical gate of duration `τ_q` per bit (`main.tex:454`). -/
noncomputable def quantumIOBandwidth (Q_tot τ_q : ℝ) : ℝ :=
  Q_tot / τ_q

section BasicPositivity

/-- Positivity of `classicalTime` for positive parameters. -/
theorem classicalTime_pos {N M t_c k : ℝ} (hN : 0 < N) (hM : 0 < M) (htc : 0 < t_c) :
    0 < classicalTime N M t_c k := by
  unfold classicalTime
  positivity

/-- Natural-exponent evaluation of `classicalTime`: `classicalTime N M t_c n = N ^ n * M * t_c`. -/
theorem classicalTime_natCast (N M t_c : ℝ) (n : ℕ) :
    classicalTime N M t_c n = N ^ n * M * t_c := by
  unfold classicalTime
  rw [Real.rpow_natCast]

/-- Constructor for `HasPracticalSpeedup` from its two runtime inequalities. -/
theorem hasPracticalSpeedup_of_le {T_max N M t_c t_q k : ℝ}
    (hfaster : quantumTime N M t_q ≤ classicalTime N M t_c k)
    (hbudget : quantumTime N M t_q ≤ T_max) :
    HasPracticalSpeedup T_max N M t_c t_q k :=
  ⟨hfaster, hbudget⟩

/-- Positivity of `quantumTime` for positive parameters. -/
theorem quantumTime_pos {N M t_q : ℝ} (hN : 0 < N) (hM : 0 < M) (htq : 0 < t_q) :
    0 < quantumTime N M t_q := by
  unfold quantumTime
  positivity

/-- Positivity of `crossoverQueries` for positive operation times. -/
theorem crossoverQueries_pos {t_c t_q k : ℝ} (htc : 0 < t_c) (htq : 0 < t_q) :
    0 < crossoverQueries t_c t_q k := by
  unfold crossoverQueries
  positivity

/-- Positivity of `maxOracleOps` for positive budget and operation times. -/
theorem maxOracleOps_pos {T_max t_c t_q k : ℝ} (hT : 0 < T_max) (htc : 0 < t_c) (htq : 0 < t_q) :
    0 < maxOracleOps T_max t_c t_q k := by
  unfold maxOracleOps
  positivity

/-- Positivity of `crossoverTime` for positive oracle complexity and operation times. -/
theorem crossoverTime_pos {M t_c t_q k : ℝ} (hM : 0 < M) (htc : 0 < t_c) (htq : 0 < t_q) :
    0 < crossoverTime M t_c t_q k := by
  unfold crossoverTime
  positivity

/-- Multiplication identity for `quantumIOBandwidth`: `quantumIOBandwidth Q_tot τ_q * τ_q = Q_tot`
whenever `τ_q ≠ 0`. -/
theorem quantumIOBandwidth_mul {Q_tot τ_q : ℝ} (hτ : τ_q ≠ 0) :
    quantumIOBandwidth Q_tot τ_q * τ_q = Q_tot := by
  unfold quantumIOBandwidth
  exact div_mul_cancel₀ Q_tot hτ

/-- Multiplication identity for `ioTime`: `ioTime D B * B = D` whenever `B ≠ 0`. -/
theorem ioTime_mul {D B : ℝ} (hB : B ≠ 0) : ioTime D B * B = D := by
  unfold ioTime
  exact div_mul_cancel₀ D hB

end BasicPositivity

section CrossoverCore

/-- Exact power relation `(crossoverQueries t_c t_q k) ^ (k - 1) = t_q / t_c` for `k > 1`. -/
theorem crossoverQueries_rpow_sub_one {t_c t_q k : ℝ} (htc : 0 < t_c) (htq : 0 < t_q)
    (hk : 1 < k) :
    crossoverQueries t_c t_q k ^ (k - 1) = t_q / t_c := by
  unfold crossoverQueries
  have hk1 : k - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt hk)
  rw [← Real.rpow_mul (div_nonneg htq.le htc.le), one_div_mul_cancel hk1, Real.rpow_one]

/-- Exact relation between `maxOracleOps`, `crossoverQueries`, and `t_q`:
`maxOracleOps T_max t_c t_q k = T_max / (t_q * crossoverQueries t_c t_q k)`. -/
theorem maxOracleOps_eq_div_crossoverQueries {T_max t_c t_q k : ℝ} (htc : 0 < t_c)
    (htq : 0 < t_q) (hk : 1 < k) :
    maxOracleOps T_max t_c t_q k = T_max / (t_q * crossoverQueries t_c t_q k) := by
  unfold maxOracleOps crossoverQueries
  have hk1 : 0 < k - 1 := sub_pos.mpr hk
  have hk1ne : k - 1 ≠ 0 := ne_of_gt hk1
  have h1 : t_q ^ k = t_q ^ (k - 1) * t_q := by
    rw [← Real.rpow_add_one htq.ne', sub_add_cancel]
  have h2 : (t_c / t_q ^ k) ^ (1 / (k - 1)) =
      (t_q * (t_q / t_c) ^ (1 / (k - 1)))⁻¹ := by
    rw [h1, div_mul_eq_div_div, Real.div_rpow (div_nonneg htc.le (by positivity)) htq.le,
      Real.div_rpow htc.le (by positivity),
      ← Real.rpow_mul htq.le, mul_one_div_cancel hk1ne, Real.rpow_one,
      Real.div_rpow htq.le htc.le, mul_inv, inv_div]
    field_simp
  rw [h2, ← div_eq_mul_inv]

/-- Exact relation `crossoverTime M t_c t_q k = M * t_q * crossoverQueries t_c t_q k`. -/
theorem crossoverTime_eq_mul_crossoverQueries {M t_c t_q k : ℝ} (htc : 0 < t_c)
    (htq : 0 < t_q) (hk : 1 < k) :
    crossoverTime M t_c t_q k = M * t_q * crossoverQueries t_c t_q k := by
  unfold crossoverTime crossoverQueries
  have hk1ne : k - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt hk)
  have h1 : t_q ^ k = t_q ^ (k - 1) * t_q := by
    rw [← Real.rpow_add_one htq.ne', sub_add_cancel]
  have h2 : (t_q ^ k / t_c) ^ (1 / (k - 1)) = t_q * (t_q / t_c) ^ (1 / (k - 1)) := by
    rw [h1, mul_div_assoc, Real.mul_rpow (by positivity) (div_nonneg htq.le htc.le),
      ← Real.rpow_mul htq.le, mul_one_div_cancel hk1ne, Real.rpow_one]
  rw [h2]
  ring

/-- Product identity `crossoverTime M t_c t_q k * maxOracleOps T_max t_c t_q k = M * T_max`. -/
theorem crossoverTime_mul_maxOracleOps {T_max M t_c t_q k : ℝ} (htc : 0 < t_c)
    (htq : 0 < t_q) (hk : 1 < k) :
    crossoverTime M t_c t_q k * maxOracleOps T_max t_c t_q k = M * T_max := by
  rw [crossoverTime_eq_mul_crossoverQueries htc htq hk,
    maxOracleOps_eq_div_crossoverQueries htc htq hk]
  have hcq : 0 < crossoverQueries t_c t_q k := crossoverQueries_pos htc htq
  field_simp [htq.ne', hcq.ne']

/-- Exact crossover query characterization (`main.tex:443-447`): for `k > 1` and positive
parameters, the quantum runtime is at most the classical runtime if and only if
`crossoverQueries t_c t_q k ≤ N`. -/
theorem quantumTime_le_classicalTime_iff {N M t_c t_q k : ℝ} (hN : 0 < N) (hM : 0 < M)
    (htc : 0 < t_c) (htq : 0 < t_q) (hk : 1 < k) :
    quantumTime N M t_q ≤ classicalTime N M t_c k ↔ crossoverQueries t_c t_q k ≤ N := by
  unfold quantumTime classicalTime
  have hk1 : 0 < k - 1 := sub_pos.mpr hk
  have hNk : N ^ k = N * N ^ (k - 1) := by
    rw [mul_comm, ← Real.rpow_add_one hN.ne', sub_add_cancel]
  rw [hNk]
  have hstep1 : N * M * t_q ≤ N * N ^ (k - 1) * M * t_c ↔ t_q ≤ N ^ (k - 1) * t_c := by
    constructor
    · intro h
      have hNM : 0 < N * M := mul_pos hN hM
      have h' : N * M * t_q ≤ N * M * (N ^ (k - 1) * t_c) := by linarith
      exact le_of_mul_le_mul_left h' hNM
    · intro h
      have hNM : 0 ≤ N * M := (mul_pos hN hM).le
      have h' := mul_le_mul_of_nonneg_left h hNM
      linarith
  rw [hstep1, ← div_le_iff₀ htc, ← crossoverQueries_rpow_sub_one htc htq hk,
    Real.rpow_le_rpow_iff (crossoverQueries_pos htc htq).le hN.le hk1]

/-- Strict crossover query characterization (`main.tex:342, 443-447`): for `k > 1` and positive
parameters, the quantum computer is strictly faster than the classical computer if and only if
`crossoverQueries t_c t_q k < N`. -/
theorem quantumTime_lt_classicalTime_iff {N M t_c t_q k : ℝ} (hN : 0 < N) (hM : 0 < M)
    (htc : 0 < t_c) (htq : 0 < t_q) (hk : 1 < k) :
    quantumTime N M t_q < classicalTime N M t_c k ↔ crossoverQueries t_c t_q k < N := by
  unfold quantumTime classicalTime
  have hk1 : 0 < k - 1 := sub_pos.mpr hk
  have hNk : N ^ k = N * N ^ (k - 1) := by
    rw [mul_comm, ← Real.rpow_add_one hN.ne', sub_add_cancel]
  rw [hNk]
  have hstep1 : N * M * t_q < N * N ^ (k - 1) * M * t_c ↔ t_q < N ^ (k - 1) * t_c := by
    constructor
    · intro h
      have hNM : 0 < N * M := mul_pos hN hM
      have h' : N * M * t_q < N * M * (N ^ (k - 1) * t_c) := by linarith
      exact lt_of_mul_lt_mul_left h' hNM.le
    · intro h
      have hNM : 0 < N * M := mul_pos hN hM
      have h' := mul_lt_mul_of_pos_left h hNM
      linarith
  rw [hstep1, ← div_lt_iff₀ htc, ← crossoverQueries_rpow_sub_one htc htq hk,
    Real.rpow_lt_rpow_iff (crossoverQueries_pos htc htq).le hN.le hk1]

/-- For small problems below the crossover scale (`0 < N < crossoverQueries t_c t_q k`), the
classical computer is strictly faster (`main.tex:342`). -/
theorem classicalTime_lt_quantumTime_of_lt_crossover {N M t_c t_q k : ℝ} (hN : 0 < N)
    (hM : 0 < M) (htc : 0 < t_c) (htq : 0 < t_q) (hk : 1 < k)
    (hsmall : N < crossoverQueries t_c t_q k) :
    classicalTime N M t_c k < quantumTime N M t_q := by
  by_contra h
  push Not at h
  have hge := (quantumTime_le_classicalTime_iff hN hM htc htq hk).mp h
  linarith

/-- At the exact crossover query count `N = crossoverQueries t_c t_q k`, quantum and classical
runtimes are equal and coincide with `crossoverTime M t_c t_q k`. -/
theorem quantumTime_eq_classicalTime_at_crossover {M t_c t_q k : ℝ} (htc : 0 < t_c)
    (htq : 0 < t_q) (hk : 1 < k) :
    quantumTime (crossoverQueries t_c t_q k) M t_q = crossoverTime M t_c t_q k ∧
      classicalTime (crossoverQueries t_c t_q k) M t_c k = crossoverTime M t_c t_q k := by
  have hN : 0 < crossoverQueries t_c t_q k := crossoverQueries_pos htc htq
  have hq : quantumTime (crossoverQueries t_c t_q k) M t_q = crossoverTime M t_c t_q k := by
    rw [crossoverTime_eq_mul_crossoverQueries htc htq hk]
    unfold quantumTime
    ring
  have hc : classicalTime (crossoverQueries t_c t_q k) M t_c k = crossoverTime M t_c t_q k := by
    rw [← hq]
    unfold classicalTime quantumTime
    have hNk : crossoverQueries t_c t_q k ^ k =
        crossoverQueries t_c t_q k * crossoverQueries t_c t_q k ^ (k - 1) := by
      rw [mul_comm, ← Real.rpow_add_one hN.ne', sub_add_cancel]
    rw [hNk, crossoverQueries_rpow_sub_one htc htq hk]
    field_simp [htc.ne']
  exact ⟨hq, hc⟩

/-- Exact time-budget characterization (`main.tex:445-447`): the quantum runtime stays within
`T_max` if and only if `N ≤ maxQueries T_max t_q M`. -/
theorem quantumTime_le_budget_iff {T_max N M t_q : ℝ} (hM : 0 < M) (htq : 0 < t_q) :
    quantumTime N M t_q ≤ T_max ↔ N ≤ maxQueries T_max t_q M := by
  unfold quantumTime maxQueries
  have hMq : 0 < t_q * M := mul_pos htq hM
  rw [le_div_iff₀ hMq]
  constructor <;> intro h <;> linarith

/-- **First main inequality of Hoefler–Häner–Troyer** (`main.tex:447`): for `k > 1` and positive
parameters, practical quantum speedup within time `T_max` is equivalent to
`(t_q / t_c) ^ (1 / (k - 1)) ≤ N ≤ T_max / (t_q * M)`. -/
theorem hasPracticalSpeedup_iff {T_max N M t_c t_q k : ℝ} (hN : 0 < N) (hM : 0 < M)
    (htc : 0 < t_c) (htq : 0 < t_q) (hk : 1 < k) :
    HasPracticalSpeedup T_max N M t_c t_q k ↔
      crossoverQueries t_c t_q k ≤ N ∧ N ≤ maxQueries T_max t_q M := by
  unfold HasPracticalSpeedup
  rw [quantumTime_le_classicalTime_iff hN hM htc htq hk, quantumTime_le_budget_iff hM htq]

/-- Strict-speedup counterpart of `hasPracticalSpeedup_iff`. -/
theorem hasStrictPracticalSpeedup_iff {T_max N M t_c t_q k : ℝ} (hN : 0 < N) (hM : 0 < M)
    (htc : 0 < t_c) (htq : 0 < t_q) (hk : 1 < k) :
    HasStrictPracticalSpeedup T_max N M t_c t_q k ↔
      crossoverQueries t_c t_q k < N ∧ N ≤ maxQueries T_max t_q M := by
  unfold HasStrictPracticalSpeedup
  rw [quantumTime_lt_classicalTime_iff hN hM htc htq hk, quantumTime_le_budget_iff hM htq]

/-- **Second main inequality of Hoefler–Häner–Troyer** (`main.tex:451`, necessity): any
practical quantum speedup with `N > 0` within budget `T_max` forces
`M ≤ T_max * (t_c / t_q ^ k) ^ (1 / (k - 1))`. -/
theorem maxOracleOps_of_hasPracticalSpeedup {T_max N M t_c t_q k : ℝ} (hN : 0 < N) (hM : 0 < M)
    (htc : 0 < t_c) (htq : 0 < t_q) (hk : 1 < k)
    (h : HasPracticalSpeedup T_max N M t_c t_q k) :
    M ≤ maxOracleOps T_max t_c t_q k := by
  obtain ⟨hlo, hhi⟩ := (hasPracticalSpeedup_iff hN hM htc htq hk).mp h
  have hle : crossoverQueries t_c t_q k ≤ maxQueries T_max t_q M := hlo.trans hhi
  unfold maxQueries at hle
  rw [maxOracleOps_eq_div_crossoverQueries htc htq hk]
  have hMq : 0 < t_q * M := mul_pos htq hM
  have hcq : 0 < t_q * crossoverQueries t_c t_q k :=
    mul_pos htq (crossoverQueries_pos htc htq)
  rw [le_div_iff₀ hMq] at hle
  rw [le_div_iff₀ hcq]
  linarith

/-- Exact existence characterization (`main.tex:447-451`): there exists a positive query count
`N > 0` achieving practical quantum speedup within time `T_max` if and only if
`M ≤ maxOracleOps T_max t_c t_q k`. -/
theorem exists_practicalSpeedup_iff {T_max M t_c t_q k : ℝ} (hM : 0 < M)
    (htc : 0 < t_c) (htq : 0 < t_q) (hk : 1 < k) :
    (∃ N > 0, HasPracticalSpeedup T_max N M t_c t_q k) ↔ M ≤ maxOracleOps T_max t_c t_q k := by
  constructor
  · rintro ⟨N, hN, h⟩
    exact maxOracleOps_of_hasPracticalSpeedup hN hM htc htq hk h
  · intro hle
    refine ⟨crossoverQueries t_c t_q k, crossoverQueries_pos htc htq, ?_⟩
    rw [hasPracticalSpeedup_iff (crossoverQueries_pos htc htq) hM htc htq hk]
    refine ⟨le_rfl, ?_⟩
    unfold maxQueries
    rw [maxOracleOps_eq_div_crossoverQueries htc htq hk] at hle
    have hMq : 0 < t_q * M := mul_pos htq hM
    have hcq : 0 < t_q * crossoverQueries t_c t_q k :=
      mul_pos htq (crossoverQueries_pos htc htq)
    rw [le_div_iff₀ hcq] at hle
    rw [le_div_iff₀ hMq]
    linarith

/-- Strict existence characterization: there exists `N > 0` achieving a strictly faster quantum
execution within `T_max` if and only if `M < maxOracleOps T_max t_c t_q k`. -/
theorem exists_strictPracticalSpeedup_iff {T_max M t_c t_q k : ℝ} (hM : 0 < M)
    (htc : 0 < t_c) (htq : 0 < t_q) (hk : 1 < k) :
    (∃ N > 0, HasStrictPracticalSpeedup T_max N M t_c t_q k) ↔
      M < maxOracleOps T_max t_c t_q k := by
  have hMq : 0 < t_q * M := mul_pos htq hM
  have hcq : 0 < t_q * crossoverQueries t_c t_q k :=
    mul_pos htq (crossoverQueries_pos htc htq)
  constructor
  · rintro ⟨N, hN, h⟩
    obtain ⟨hlo, hhi⟩ := (hasStrictPracticalSpeedup_iff hN hM htc htq hk).mp h
    have hlt : crossoverQueries t_c t_q k < maxQueries T_max t_q M := lt_of_lt_of_le hlo hhi
    unfold maxQueries at hlt
    rw [maxOracleOps_eq_div_crossoverQueries htc htq hk, lt_div_iff₀ hcq]
    rw [lt_div_iff₀ hMq] at hlt
    linarith
  · intro hlt
    rw [maxOracleOps_eq_div_crossoverQueries htc htq hk, lt_div_iff₀ hcq] at hlt
    have hlo_lt_hi : crossoverQueries t_c t_q k < maxQueries T_max t_q M := by
      unfold maxQueries
      rw [lt_div_iff₀ hMq]
      linarith
    have hN : 0 < maxQueries T_max t_q M :=
      lt_trans (crossoverQueries_pos htc htq) hlo_lt_hi
    refine ⟨maxQueries T_max t_q M, hN, ?_⟩
    rw [hasStrictPracticalSpeedup_iff hN hM htc htq hk]
    exact ⟨hlo_lt_hi, le_rfl⟩

/-- The crossover time stays within `T_max` if and only if `M ≤ maxOracleOps T_max t_c t_q k`. -/
theorem crossoverTime_le_iff {T_max M t_c t_q k : ℝ} (hT : 0 < T_max) (htc : 0 < t_c)
    (htq : 0 < t_q) (hk : 1 < k) :
    crossoverTime M t_c t_q k ≤ T_max ↔ M ≤ maxOracleOps T_max t_c t_q k := by
  have hMmax : 0 < maxOracleOps T_max t_c t_q k := maxOracleOps_pos hT htc htq
  rw [← mul_le_mul_iff_left₀ hMmax, crossoverTime_mul_maxOracleOps htc htq hk, mul_comm T_max,
    mul_le_mul_iff_left₀ hT]

end CrossoverCore

section ThroughputAndSmallExponents

/-- Throughput form of `crossoverQueries`: with `t_c = R_c⁻¹` and `t_q = R_q⁻¹`,
`crossoverQueries R_c⁻¹ R_q⁻¹ k = (R_c / R_q) ^ (1 / (k - 1))`. -/
theorem crossoverQueries_of_throughput (R_c R_q k : ℝ) :
    crossoverQueries R_c⁻¹ R_q⁻¹ k = (R_c / R_q) ^ (1 / (k - 1)) := by
  unfold crossoverQueries
  rw [div_inv_eq_mul, inv_mul_eq_div]

/-- Throughput form of `maxOracleOps`: with `t_c = R_c⁻¹` and `t_q = R_q⁻¹`,
`maxOracleOps T_max R_c⁻¹ R_q⁻¹ k = T_max * (R_q ^ k / R_c) ^ (1 / (k - 1))`. -/
theorem maxOracleOps_of_throughput {R_q : ℝ} (hRq : 0 < R_q) (T_max R_c k : ℝ) :
    maxOracleOps T_max R_c⁻¹ R_q⁻¹ k = T_max * (R_q ^ k / R_c) ^ (1 / (k - 1)) := by
  unfold maxOracleOps
  rw [Real.inv_rpow hRq.le, div_inv_eq_mul, inv_mul_eq_div]

/-- Throughput form of `crossoverTime`: with `t_c = R_c⁻¹` and `t_q = R_q⁻¹`,
`crossoverTime M R_c⁻¹ R_q⁻¹ k = M * (R_c / R_q ^ k) ^ (1 / (k - 1))`. -/
theorem crossoverTime_of_throughput {R_q : ℝ} (hRq : 0 < R_q) (M R_c k : ℝ) :
    crossoverTime M R_c⁻¹ R_q⁻¹ k = M * (R_c / R_q ^ k) ^ (1 / (k - 1)) := by
  unfold crossoverTime
  rw [Real.inv_rpow hRq.le, div_inv_eq_mul, inv_mul_eq_div]

/-- Factored throughput form:
`maxOracleOps T_max R_c⁻¹ R_q⁻¹ k = T_max * R_q * (R_q / R_c) ^ (1 / (k - 1))`. -/
theorem maxOracleOps_of_throughput_eq_mul {T_max R_c R_q k : ℝ} (hRc : 0 < R_c) (hRq : 0 < R_q)
    (hk : 1 < k) :
    maxOracleOps T_max R_c⁻¹ R_q⁻¹ k = T_max * R_q * (R_q / R_c) ^ (1 / (k - 1)) := by
  rw [maxOracleOps_of_throughput hRq]
  have hk1ne : k - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt hk)
  have h1 : R_q ^ k = R_q ^ (k - 1) * R_q := by
    rw [← Real.rpow_add_one hRq.ne', sub_add_cancel]
  rw [h1, mul_div_assoc, Real.mul_rpow (by positivity) (div_nonneg hRq.le hRc.le),
    ← Real.rpow_mul hRq.le, mul_one_div_cancel hk1ne, Real.rpow_one]
  ring

/-- Quadratic speedup (`k = 2`) crossover query count: `crossoverQueries t_c t_q 2 = t_q / t_c`
(`main.tex:346`). -/
theorem crossoverQueries_two (t_c t_q : ℝ) :
    crossoverQueries t_c t_q 2 = t_q / t_c := by
  unfold crossoverQueries
  norm_num

/-- Quadratic speedup (`k = 2`) throughput crossover count:
`crossoverQueries R_c⁻¹ R_q⁻¹ 2 = R_c / R_q`. -/
theorem crossoverQueries_two_of_throughput (R_c R_q : ℝ) :
    crossoverQueries R_c⁻¹ R_q⁻¹ 2 = R_c / R_q := by
  rw [crossoverQueries_of_throughput]
  norm_num

/-- Quadratic speedup (`k = 2`) maximum oracle operations:
`maxOracleOps T_max t_c t_q 2 = T_max * (t_c / t_q ^ 2)`. -/
theorem maxOracleOps_two (T_max t_c t_q : ℝ) :
    maxOracleOps T_max t_c t_q 2 = T_max * (t_c / t_q ^ 2) := by
  unfold maxOracleOps
  norm_num

/-- Quadratic speedup (`k = 2`) maximum oracle operations in throughput form:
`maxOracleOps T_max R_c⁻¹ R_q⁻¹ 2 = T_max * (R_q ^ 2 / R_c)`. -/
theorem maxOracleOps_two_of_throughput {R_q : ℝ} (hRq : 0 < R_q) (T_max R_c : ℝ) :
    maxOracleOps T_max R_c⁻¹ R_q⁻¹ 2 = T_max * (R_q ^ 2 / R_c) := by
  rw [maxOracleOps_of_throughput hRq]
  norm_num

/-- Quadratic speedup (`k = 2`) crossover time in throughput form:
`crossoverTime M R_c⁻¹ R_q⁻¹ 2 = M * (R_c / R_q ^ 2)`. -/
theorem crossoverTime_two_of_throughput {R_q : ℝ} (hRq : 0 < R_q) (M R_c : ℝ) :
    crossoverTime M R_c⁻¹ R_q⁻¹ 2 = M * (R_c / R_q ^ 2) := by
  rw [crossoverTime_of_throughput hRq]
  norm_num

/-- Cubic speedup (`k = 3`) maximum oracle operations:
`maxOracleOps T_max t_c t_q 3 = T_max * Real.sqrt (t_c / t_q ^ 3)`. -/
theorem maxOracleOps_three (T_max t_c t_q : ℝ) :
    maxOracleOps T_max t_c t_q 3 = T_max * Real.sqrt (t_c / t_q ^ 3) := by
  unfold maxOracleOps
  rw [Real.sqrt_eq_rpow]
  norm_num

/-- Cubic speedup (`k = 3`) squared algebraic form in terms of throughputs:
`(maxOracleOps T_max R_c⁻¹ R_q⁻¹ 3) ^ 2 = T_max ^ 2 * (R_q ^ 3 / R_c)`. -/
theorem maxOracleOps_three_sq_of_throughput {R_c R_q : ℝ} (hRc : 0 < R_c) (hRq : 0 < R_q)
    (T_max : ℝ) :
    maxOracleOps T_max R_c⁻¹ R_q⁻¹ 3 ^ 2 = T_max ^ 2 * (R_q ^ 3 / R_c) := by
  rw [maxOracleOps_of_throughput hRq, mul_pow]
  have h3 : (3 : ℝ) - 1 = 2 := by norm_num
  rw [h3, ← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul (by positivity)]
  norm_num

/-- Quartic speedup (`k = 4`) cubed algebraic form in terms of throughputs:
`(maxOracleOps T_max R_c⁻¹ R_q⁻¹ 4) ^ 3 = T_max ^ 3 * (R_q ^ 4 / R_c)`. -/
theorem maxOracleOps_four_cube_of_throughput {R_c R_q : ℝ} (hRc : 0 < R_c) (hRq : 0 < R_q)
    (T_max : ℝ) :
    maxOracleOps T_max R_c⁻¹ R_q⁻¹ 4 ^ 3 = T_max ^ 3 * (R_q ^ 4 / R_c) := by
  rw [maxOracleOps_of_throughput hRq, mul_pow]
  have h4 : (4 : ℝ) - 1 = 3 := by norm_num
  rw [h4, ← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul (by positivity)]
  norm_num

end ThroughputAndSmallExponents

section AsymptoticsAndScaling

/-- **Asymptotic quantum advantage for all `k > 1`** (`main.tex:439`): for any polynomial
speedup exponent `k > 1` and positive parameters `M, t_c, t_q`, the ratio of quantum runtime
to classical runtime tends to `0` as `N → ∞`. -/
theorem tendsto_quantumTime_div_classicalTime {M t_c t_q k : ℝ} (hM : 0 < M) (htc : 0 < t_c)
    (hk : 1 < k) :
    Tendsto (fun N : ℝ ↦ quantumTime N M t_q / classicalTime N M t_c k) atTop (𝓝 0) := by
  have hk1 : 0 < k - 1 := sub_pos.mpr hk
  have hlim : Tendsto (fun N : ℝ ↦ (t_q / t_c) * N ^ (-(k - 1))) atTop (𝓝 0) := by
    simpa [mul_zero] using (tendsto_rpow_neg_atTop hk1).const_mul (t_q / t_c)
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with N hN
  unfold quantumTime classicalTime
  have hNk : N ^ k = N * N ^ (k - 1) := by
    rw [mul_comm, ← Real.rpow_add_one hN.ne', sub_add_cancel]
  rw [hNk, Real.rpow_neg hN.le]
  field_simp [hN.ne', hM.ne', htc.ne']

/-- When `t_c < t_q` (each quantum operation is slower than a classical one), increasing the
polynomial speedup degree `k > 1` strictly decreases the crossover query count (`main.tex:363`). -/
theorem crossoverQueries_strictAnti_exponent {t_c t_q k₁ k₂ : ℝ} (htc : 0 < t_c)
    (hctq : t_c < t_q) (hk₁ : 1 < k₁) (hk : k₁ < k₂) :
    crossoverQueries t_c t_q k₂ < crossoverQueries t_c t_q k₁ := by
  unfold crossoverQueries
  have hbase : 1 < t_q / t_c := (one_lt_div htc).mpr hctq
  have hexp : 1 / (k₂ - 1) < 1 / (k₁ - 1) := by
    apply one_div_lt_one_div_of_lt (sub_pos.mpr hk₁)
    linarith
  exact Real.rpow_lt_rpow_of_exponent_lt hbase hexp

/-- When `t_c < t_q`, increasing the polynomial speedup degree `k > 1` strictly increases the
maximum affordable oracle operation budget `maxOracleOps` (`main.tex:363`). -/
theorem maxOracleOps_strictMono_exponent {T_max t_c t_q k₁ k₂ : ℝ} (hT : 0 < T_max)
    (htc : 0 < t_c) (hctq : t_c < t_q) (hk₁ : 1 < k₁) (hk : k₁ < k₂) :
    maxOracleOps T_max t_c t_q k₁ < maxOracleOps T_max t_c t_q k₂ := by
  have htq : 0 < t_q := lt_trans htc hctq
  have hk₂ : 1 < k₂ := lt_trans hk₁ hk
  rw [maxOracleOps_eq_div_crossoverQueries htc htq hk₁,
    maxOracleOps_eq_div_crossoverQueries htc htq hk₂]
  have hcq : crossoverQueries t_c t_q k₂ < crossoverQueries t_c t_q k₁ :=
    crossoverQueries_strictAnti_exponent htc hctq hk₁ hk
  exact div_lt_div_of_pos_left hT
    (mul_pos htq (crossoverQueries_pos htc htq))
    (mul_lt_mul_of_pos_left hcq htq)

/-- Whenever `t_c < t_q` and `k > 1`, `maxOracleOps` is strictly bounded above by the total
number of quantum operations `T_max / t_q` executable in time `T_max`. -/
theorem maxOracleOps_lt_totalQuantumOps {T_max t_c t_q k : ℝ} (hT : 0 < T_max)
    (htc : 0 < t_c) (hctq : t_c < t_q) (hk : 1 < k) :
    maxOracleOps T_max t_c t_q k < T_max / t_q := by
  have htq : 0 < t_q := lt_trans htc hctq
  rw [maxOracleOps_eq_div_crossoverQueries htc htq hk]
  have hcq : 1 < crossoverQueries t_c t_q k := by
    unfold crossoverQueries
    exact Real.one_lt_rpow ((one_lt_div htc).mpr hctq) (one_div_pos.mpr (sub_pos.mpr hk))
  have hmul : t_q < t_q * crossoverQueries t_c t_q k := by nlinarith
  exact div_lt_div_of_pos_left hT htq hmul

/-- Exact scaling under a factor-`α` speedup in quantum per-operation rate (`t_q ↦ t_q / α`,
`main.tex:365`): `maxOracleOps` scales by `α ^ (k / (k - 1))`. -/
theorem maxOracleOps_scale_quantum {T_max t_c t_q k α : ℝ} (htc : 0 < t_c) (htq : 0 < t_q)
    (hα : 0 < α) :
    maxOracleOps T_max t_c (t_q / α) k = α ^ (k / (k - 1)) * maxOracleOps T_max t_c t_q k := by
  unfold maxOracleOps
  rw [Real.div_rpow htq.le hα.le, div_div_eq_mul_div, mul_comm t_c, mul_div_assoc,
    Real.mul_rpow (by positivity) (div_nonneg htc.le (by positivity)),
    ← Real.rpow_mul hα.le, mul_one_div]
  ring

/-- Exact scaling under a factor-`S` slowdown of the classical computer (`t_c ↦ S * t_c`,
`main.tex:430`): `maxOracleOps` scales by `S ^ (1 / (k - 1))`. -/
theorem maxOracleOps_scale_classical {T_max t_c t_q k S : ℝ} (htc : 0 < t_c) (htq : 0 < t_q)
    (hS : 0 < S) :
    maxOracleOps T_max (S * t_c) t_q k = S ^ (1 / (k - 1)) * maxOracleOps T_max t_c t_q k := by
  unfold maxOracleOps
  rw [mul_div_assoc, Real.mul_rpow hS.le (div_nonneg htc.le (by positivity))]
  ring

end AsymptoticsAndScaling

section IOBottleneck

/-- **I/O bottleneck theorem** (`main.tex:340, 453-454`): if a quantum execution must transfer
`D > 0` bits at bandwidth `B_q` (so `T_q ≥ D / B_q`), while a classical solution finishes in
time `T_c ≤ γ * (D / B_c)` with overhead factor `γ < B_c / B_q`, then the classical computer is
strictly faster for every positive data volume `D > 0` (no crossover exists). -/
theorem io_bottleneck_eliminates_speedup {D B_c B_q γ T_c T_q : ℝ} (hD : 0 < D) (hBc : 0 < B_c)
    (hBq : 0 < B_q) (hγ : γ < B_c / B_q) (hTc : T_c ≤ γ * ioTime D B_c)
    (hTq : ioTime D B_q ≤ T_q) :
    T_c < T_q := by
  have h1 : γ * ioTime D B_c < ioTime D B_q := by
    unfold ioTime
    have hmul : γ * (D / B_c) < (B_c / B_q) * (D / B_c) :=
      mul_lt_mul_of_pos_right hγ (div_pos hD hBc)
    have hsimp : (B_c / B_q) * (D / B_c) = D / B_q := by field_simp [hBc.ne', hBq.ne']
    linarith
  exact lt_of_le_of_lt hTc (lt_of_lt_of_le h1 hTq)

/-- In particular, when a problem is strictly I/O-bound on both machines (`T_c = D / B_c` and
`T_q = D / B_q`) with `B_q < B_c`, the quantum slowdown factor is exactly `B_c / B_q > 1`. -/
theorem ioTime_ratio {D B_c B_q : ℝ} (hD : 0 < D) (hBc : 0 < B_c) (hBq : 0 < B_q) :
    ioTime D B_q / ioTime D B_c = B_c / B_q := by
  unfold ioTime
  field_simp [hD.ne', hBc.ne', hBq.ne']

end IOBottleneck

end Papers.arxiv_2307_00523
