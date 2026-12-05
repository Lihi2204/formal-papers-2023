module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikkel Abrahamsen, Sarita de Berg, Lucas
   Meijer, André Nusser, Leonidas Theocharous, "Clustering with Few Disks to Minimize the Sum of
   Radii", arXiv:2312.08803, https://arxiv.org/abs/2312.08803. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.DataStructure.StateTransition.CostHoare
public import CslibFrontier.DataStructure.StateTransition.ExpectedAmortized
public import CslibFrontier.Foundations.Analysis.Asymptotics.CostBound
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2312_08803.AlgThree
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Operation-Level `CostHoare` Contracts and Asymptotic Bounds (Theorems 1, 2, and 3)

This module turns the exact operation counts of **Algorithm 1** (`twoMinSumRadiusClient`,
`AlgTwo.lean`) and repaired **Algorithm 2** (`threeMinSumRadiusClient`, `AlgThree.lean`) into
demonic `Cslib.DataStructure.StateTransitionSpec.CostHoare` contracts, expected-amortized bounds
via `Cslib.DataStructure.expectedAmortizedSequence`, and monotone `Asymptotics.IsBigO` /
`Cslib.CostIsBigO` complexity theorems matching:

* **Theorem 1 (, `main.tex:217–219`)**: planar 2-MinSumRadius in expected
  `O(n log² n log² log n)` or worst-case `O(n log⁴ n)` time (using Megiddo '83 static MED and
  Eppstein '92 dynamic MED charges).
* **Theorem 2 (`main.tex:345–347`)**: `d`-dimensional 2-MinSumRadius in
  `O(n ^ (2 - 1 / (⌈d/2⌉ + 1) + ε))` time for every `d ≥ 1` and `ε > 0` (using Megiddo '83 /
  Welzl '91 static MEB and Agarwal–Matoušek '95 dynamic MEB charges).
* **Theorem 3 (, `main.tex:412–414`)**: planar 3-MinSumRadius in expected
  `O(n² log² n log² log n)` or worst-case `O(n² log⁴ n)` time (with the repaired Algorithm 2).

As in `CslibFrontier.Algorithms.Lean.Dijkstra.Cost`, these are operation-level resource contracts
over `minSumRadiusSpec d`: pure host-language continuations are uncharged, while every static MEB
call, dynamic MEB update, radius query, clear, and comparison is charged explicitly.

## Main definitions

* `budgetTwo`, `budgetThree`: exact monotone operation-level budgets for Algorithms 1 and 2.
* `eppsteinExpectedCharge`, `eppsteinWorstCaseCharge`, `agarwalMatousekCharge`: monotone natural
  charge envelopes matching Eppstein '92 and Agarwal–Matoušek '95.

## Main results

* `costHoare_twoMinSumRadius`, `costHoare_threeMinSumRadius`: exact `CostHoare` contracts.
* `expectedAmortized_of_historyBounded`: randomized expected-amortized potential transfer via
  `Cslib.DataStructure.expectedAmortizedSequence`.
* `thm_k2_expected`, `thm_k2_worstCase`, `thm_k2_costIsBigO_expected`,
  `thm_k2_costIsBigO_worstCase`: **Theorem 1**.
* `thm_k2_Rd`, `thm_k2_Rd_costIsBigO`: **Theorem 2** (`main.tex:345–347`).
* `thm_k3_expected`, `thm_k3_worstCase`, `thm_k3_costIsBigO_expected`,
  `thm_k3_costIsBigO_worstCase`: **Theorem 3**.
-/

public section

namespace Papers.arxiv_2312_08803

open Asymptotics Cslib Cslib.DataStructure Filter
open scoped ENNReal

section Budgets

/-- Exact operation-level budget of **Algorithm 1** in `ℝ^d` on an `n`-point set when static MEB
calls cost at most `cStat`, dynamic MEB updates cost at most `cDyn`, and primitive queries /
comparisons cost at most `cQ`. -/
def budgetTwo (d cStat cDyn cQ n : ℕ) : ℕ :=
  2 * cStat + (d + 1) * (3 * n) * cDyn + (d + 1) * (n * Nat.clog 2 n + 2 * n + 2) * cQ

/-- `budgetTwo` is monotone in its charges and in `n`. -/
theorem budgetTwo_mono {d cStat cStat' cDyn cDyn' cQ cQ' n n' : ℕ}
    (hS : cStat ≤ cStat') (hD : cDyn ≤ cDyn') (hQ : cQ ≤ cQ') (hn : n ≤ n') :
    budgetTwo d cStat cDyn cQ n ≤ budgetTwo d cStat' cDyn' cQ' n' := by
  unfold budgetTwo
  have hclog : Nat.clog 2 n ≤ Nat.clog 2 n' := Nat.clog_mono_right 2 hn
  gcongr

/-- Exact operation-level budget of repaired **Algorithm 2** in `ℝ²` on an `n`-point set. -/
def budgetThree (cStat cDyn cQ n : ℕ) : ℕ :=
  (18 * n + 21) * cStat +
  (54 * n ^ 2 + 63 * n) * cDyn +
  ((18 * n + 24) * (n * Nat.clog 2 n) + 36 * n ^ 2 + 90 * n + 54) * cQ

/-- `budgetThree` is monotone in its charges and in `n`. -/
theorem budgetThree_mono {cStat cStat' cDyn cDyn' cQ cQ' n n' : ℕ}
    (hS : cStat ≤ cStat') (hD : cDyn ≤ cDyn') (hQ : cQ ≤ cQ') (hn : n ≤ n') :
    budgetThree cStat cDyn cQ n ≤ budgetThree cStat' cDyn' cQ' n' := by
  unfold budgetThree
  have hclog : Nat.clog 2 n ≤ Nat.clog 2 n' := Nat.clog_mono_right 2 hn
  gcongr

/-- Predicate expressing that `charge` respects per-kind upper bounds `(cStat, cDyn, cQ)` on all
states and operations bounded by `P`. -/
def ChargeBoundedBy {d : ℕ} (P : Finset (Point d))
    (charge : MEBState d → MinSumRadiusOp d → ℕ) (cStat cDyn cQ : ℕ) : Prop :=
  (∀ s Q, StateSubset P s → Q ⊆ P →
    charge s (.definingSet Q) ≤ cStat ∧ charge s (.staticRadius Q) ≤ cStat) ∧
  (∀ s p, StateSubset P s →
    charge s (.insertLeft p) ≤ cDyn ∧ charge s (.insertRight p) ≤ cDyn ∧
    charge s (.deleteRight p) ≤ cDyn) ∧
  (∀ s o, StateSubset P s → opKind o = .query → charge s o ≤ cQ)

/-- A constant per-operation charge `k` satisfies `ChargeBoundedBy P` whenever `k ≤ cStat`,
`k ≤ cDyn`, and `k ≤ cQ`. -/
theorem chargeBoundedBy_const {d : ℕ} (P : Finset (Point d)) {k cStat cDyn cQ : ℕ}
    (hS : k ≤ cStat) (hD : k ≤ cDyn) (hQ : k ≤ cQ) :
    ChargeBoundedBy P (fun _ _ ↦ k) cStat cDyn cQ :=
  ⟨fun _ _ _ _ ↦ ⟨hS, hS⟩, fun _ _ _ ↦ ⟨hD, hD, hD⟩, fun _ _ _ _ ↦ hQ⟩

/-- **Exact `CostHoare` contract for Algorithm 1** in `ℝ^d` (`d ≥ 1`). -/
theorem costHoare_twoMinSumRadius {d : ℕ} [NeZero d] (P : Finset (Point d))
    (charge : MEBState d → MinSumRadiusOp d → ℕ) {cStat cDyn cQ : ℕ}
    (hB : ChargeBoundedBy P charge cStat cDyn cQ) :
    (minSumRadiusSpec d).CostHoare charge (· = (∅, ∅)) (twoMinSumRadiusClient P)
      (fun sol _ ↦ IsOptimalClustering P sol)
      (fun _ ↦ budgetTwo d cStat cDyn cQ P.card) := by
  rw [StateTransitionSpec.costHoare_iff_ofFn, StateTransitionSpec.hoare_iff_ofFn]
  refine ⟨?_, ?_⟩
  · rintro _ rfl
    refine ⟨?_, twoMinSumRadiusClient_correct P⟩
    exact (minSumRadiusSpec d).validHistory_of_forall_valid (fun _ _ ↦ trivial) _ _
  · rintro _ rfl
    have hcnt := twoMinSumRadiusClient_counts P
    have htot := totalCost_le_of_historyBounded charge hB.1 hB.2.1 hB.2.2 hcnt.2.2.2
    refine htot.trans ?_
    unfold budgetTwo
    exact Nat.add_le_add
      (Nat.add_le_add (Nat.mul_le_mul_right cStat hcnt.1)
        (Nat.mul_le_mul_right cDyn hcnt.2.1))
      (Nat.mul_le_mul_right cQ hcnt.2.2.1)

/-- **Exact `CostHoare` contract for repaired Algorithm 2** in `ℝ²`. -/
theorem costHoare_threeMinSumRadius (P : Finset (Point 2))
    (charge : MEBState 2 → MinSumRadiusOp 2 → ℕ) {cStat cDyn cQ : ℕ}
    (hB : ChargeBoundedBy P charge cStat cDyn cQ) :
    (minSumRadiusSpec 2).CostHoare charge (· = (∅, ∅)) (threeMinSumRadiusClient P)
      (fun sol _ ↦ IsOptimalClustering P sol)
      (fun _ ↦ budgetThree cStat cDyn cQ P.card) := by
  rw [StateTransitionSpec.costHoare_iff_ofFn, StateTransitionSpec.hoare_iff_ofFn]
  refine ⟨?_, ?_⟩
  · rintro _ rfl
    refine ⟨?_, threeMinSumRadiusClient_correct P⟩
    exact (minSumRadiusSpec 2).validHistory_of_forall_valid (fun _ _ ↦ trivial) _ _
  · rintro _ rfl
    have hcnt := threeMinSumRadiusClient_counts P
    have htot := totalCost_le_of_historyBounded charge hB.1 hB.2.1 hB.2.2 hcnt.2.2.2
    refine htot.trans ?_
    unfold budgetThree
    exact Nat.add_le_add
      (Nat.add_le_add (Nat.mul_le_mul_right cStat hcnt.1)
        (Nat.mul_le_mul_right cDyn hcnt.2.1))
      (Nat.mul_le_mul_right cQ hcnt.2.2.1)

/-- **Expected-amortized potential transfer** via `Cslib.DataStructure.expectedAmortizedSequence`:
any randomized implementation whose single-step expected time `T` plus potential change is bounded
by `(charge s o : ℝ≥0∞)` along a bounded history `os` has total expected time plus final potential
bounded by `((minSumRadiusSpec d).totalCost charge s os : ℝ≥0∞) + potential ν₀`. -/
theorem expectedAmortized_of_historyBounded {d : ℕ} {α : Type*}
    (charge : MEBState d → MinSumRadiusOp d → ℕ)
    (potential : PMF α → ℝ≥0∞)
    (inv : MEBState d → List (MinSumRadiusOp d) → PMF α → Prop)
    (exec : List (MinSumRadiusOp d) → PMF α → PMF α → ℝ≥0∞ → ℝ≥0∞ → Prop)
    (hempty : ∀ ν, exec [] ν ν 0 0)
    (hstep : ∀ s o ops ν, inv s (o :: ops) ν →
      ∃ ν₁ T, inv (minSumRadiusStep s o).1 ops ν₁ ∧
        T + potential ν₁ ≤ (charge s o : ℝ≥0∞) + potential ν ∧
        ∀ νf Tr Cr, exec ops ν₁ νf Tr Cr →
          exec (o :: ops) ν νf (T + Tr) ((charge s o : ℝ≥0∞) + Cr))
    (s : MEBState d) (os : List (MinSumRadiusOp d)) (ν₀ : PMF α) (hi : inv s os ν₀) :
    ∃ νf T, exec os ν₀ νf T ((minSumRadiusSpec d).totalCost charge s os : ℝ≥0∞) ∧
      inv ((minSumRadiusSpec d).run s os).1 [] νf ∧
      T + potential νf ≤ ((minSumRadiusSpec d).totalCost charge s os : ℝ≥0∞) + potential ν₀ := by
  -- Direct induction pairing `expectedAmortizedSequence` with the exact totalCost accumulator
  induction os generalizing s ν₀ with
  | nil =>
    exact ⟨ν₀, 0, by simpa using hempty ν₀, hi, by simp⟩
  | cons o ops ih =>
    rcases hstep s o ops ν₀ hi with ⟨ν₁, T₁, hi₁, hpot₁, hext⟩
    rcases ih (minSumRadiusStep s o).1 ν₁ hi₁ with ⟨νf, Tr, hexec_r, hif, hpot_r⟩
    have hrun_step : ((minSumRadiusSpec d).run s (o :: ops)).1 =
        ((minSumRadiusSpec d).run (minSumRadiusStep s o).1 ops).1 := by
      simp [StateTransitionSpec.run_cons]
    have hcost_step : ((minSumRadiusSpec d).totalCost charge s (o :: ops) : ℝ≥0∞) =
        (charge s o : ℝ≥0∞) +
          ((minSumRadiusSpec d).totalCost charge (minSumRadiusStep s o).1 ops : ℝ≥0∞) := by
      rw [StateTransitionSpec.totalCost_cons, Nat.cast_add]
    refine ⟨νf, T₁ + Tr, ?_, ?_, ?_⟩
    · rw [hcost_step]
      exact hext νf Tr _ hexec_r
    · rwa [hrun_step]
    · rw [hcost_step]
      calc (T₁ + Tr) + potential νf
          = T₁ + (Tr + potential νf) := by ac_rfl
        _ ≤ T₁ + (((minSumRadiusSpec d).totalCost charge (minSumRadiusStep s o).1 ops : ℝ≥0∞) +
              potential ν₁) := add_le_add le_rfl hpot_r
        _ = ((minSumRadiusSpec d).totalCost charge (minSumRadiusStep s o).1 ops : ℝ≥0∞) +
              (T₁ + potential ν₁) := by ac_rfl
        _ ≤ ((minSumRadiusSpec d).totalCost charge (minSumRadiusStep s o).1 ops : ℝ≥0∞) +
              ((charge s o : ℝ≥0∞) + potential ν₀) := add_le_add le_rfl hpot₁
        _ = ((charge s o : ℝ≥0∞) +
              ((minSumRadiusSpec d).totalCost charge (minSumRadiusStep s o).1 ops : ℝ≥0∞)) +
              potential ν₀ := by ac_rfl

/-- Direct wrapper connecting `expectedAmortizedSequence` to an arbitrary client operation list
whose step charges are bounded by a state-independent per-step function `stepCharge`. -/
theorem expectedAmortized_client_seq {d : ℕ} {α : Type*}
    (potential : PMF α → ℝ≥0∞)
    (inv : List (MinSumRadiusOp d) → PMF α → Prop)
    (exec : List (MinSumRadiusOp d) → PMF α → PMF α → ℝ≥0∞ → ℝ≥0∞ → Prop)
    (hempty : ∀ ν, exec [] ν ν 0 0)
    (hadv : ∀ o ops ν, inv (o :: ops) ν →
      ∃ ν₁ T C, inv ops ν₁ ∧ T + potential ν₁ ≤ C + potential ν ∧
        ∀ νf Tr Cr, exec ops ν₁ νf Tr Cr → exec (o :: ops) ν νf (T + Tr) (C + Cr))
    (p : (minSumRadiusSpec d).Client (Fin 2 → Finset (Point d)))
    (ν₀ : PMF α) (hi : inv ((minSumRadiusSpec d).clientHistory (∅, ∅) p) ν₀) :
    ∃ νf T C, exec ((minSumRadiusSpec d).clientHistory (∅, ∅) p) ν₀ νf T C ∧
      inv [] νf ∧ T + potential νf ≤ C + potential ν₀ :=
  expectedAmortizedSequence potential inv exec hempty hadv
    ((minSumRadiusSpec d).clientHistory (∅, ∅) p) ν₀ hi

end Budgets

section Asymptotics

/-! ### Elementary Logarithmic and Power Bounds -/

/-- For `n ≥ 2`, `⌈log₂ n⌉ ≤ 2 ln n + 1`. -/
private theorem nat_clog_two_le (n : ℕ) (hn : 2 ≤ n) :
    (Nat.clog 2 n : ℝ) ≤ 2 * Real.log n + 1 := by
  have hk1 : 1 ≤ Nat.clog 2 n := by
    have : Nat.clog 2 2 ≤ Nat.clog 2 n := Nat.clog_mono_right 2 hn
    simpa [Nat.clog_of_one_lt] using this
  have hlt_pow : 2 ^ (Nat.clog 2 n - 1) < n := by
    by_contra hge
    push Not at hge
    have hle := (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mpr hge
    omega
  have hpos_lhs : (0 : ℝ) < (2 : ℝ) ^ (Nat.clog 2 n - 1) := by positivity
  have hlt_real : ((2 : ℝ) ^ (Nat.clog 2 n - 1)) < (n : ℝ) := by exact_mod_cast hlt_pow
  have hlog_lt : Real.log ((2 : ℝ) ^ (Nat.clog 2 n - 1)) < Real.log (n : ℝ) :=
    Real.log_lt_log hpos_lhs hlt_real
  rw [Real.log_pow] at hlog_lt
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hk_cast : ((Nat.clog 2 n - 1 : ℕ) : ℝ) = (Nat.clog 2 n : ℝ) - 1 := by
    simpa using Nat.cast_sub (R := ℝ) hk1
  rw [hk_cast] at hlog_lt
  have hnn : (0 : ℝ) ≤ (Nat.clog 2 n : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (Nat.clog 2 n : ℝ) := by exact_mod_cast hk1
    linarith
  nlinarith

/-- For `n ≥ 21`, `3 < ln n` and `1 < ln (ln n)`. -/
private theorem three_lt_log_and_one_lt_log_log (n : ℕ) (hn : 21 ≤ n) :
    3 < Real.log n ∧ 1 < Real.log (Real.log n) := by
  have hexp1 : Real.exp 1 < 2.72 := by
    have := Real.exp_one_lt_d9
    linarith
  have hexp3 : Real.exp 3 < (n : ℝ) := by
    have h3 : Real.exp 3 = (Real.exp 1) ^ 3 := by
      rw [← Real.exp_nat_mul]
      norm_num
    have h21 : (21 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hpow : (Real.exp 1) ^ 3 < 21 := by
      have h0 : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
      nlinarith [sq_nonneg (Real.exp 1)]
    linarith
  have hlog3 : 3 < Real.log n := by
    rw [Real.lt_log_iff_exp_lt (by positivity)]
    exact hexp3
  have hloglog1 : 1 < Real.log (Real.log n) := by
    rw [Real.lt_log_iff_exp_lt (by linarith)]
    linarith
  exact ⟨hlog3, hloglog1⟩

/-- Monotone natural charge envelope matching Eppstein '92 expected amortized `O(log² n log² log n)`
dynamic MED updates. -/
def eppsteinExpectedCharge (C n : ℕ) : ℕ :=
  C * (Nat.clog 2 (n + 2)) ^ 2 * (Nat.clog 2 (Nat.clog 2 (n + 2) + 2)) ^ 2

/-- `eppsteinExpectedCharge C` is monotone in `n`. -/
theorem eppsteinExpectedCharge_mono (C : ℕ) : Monotone (eppsteinExpectedCharge C) := by
  intro m n hmn
  unfold eppsteinExpectedCharge
  have h1 : Nat.clog 2 (m + 2) ≤ Nat.clog 2 (n + 2) := Nat.clog_mono_right 2 (by omega)
  have h2 : Nat.clog 2 (Nat.clog 2 (m + 2) + 2) ≤ Nat.clog 2 (Nat.clog 2 (n + 2) + 2) :=
    Nat.clog_mono_right 2 (by omega)
  gcongr

/-- For every `C` and `n`, `C ≤ eppsteinExpectedCharge C n`. -/
theorem le_eppsteinExpectedCharge (C n : ℕ) : C ≤ eppsteinExpectedCharge C n := by
  unfold eppsteinExpectedCharge
  have h1 : 1 ≤ Nat.clog 2 (n + 2) := by
    have : Nat.clog 2 2 ≤ Nat.clog 2 (n + 2) := Nat.clog_mono_right 2 (by omega)
    have h2 : Nat.clog 2 2 = 1 := by decide
    omega
  have h2 : 1 ≤ Nat.clog 2 (Nat.clog 2 (n + 2) + 2) := by
    have : Nat.clog 2 2 ≤ Nat.clog 2 (Nat.clog 2 (n + 2) + 2) := Nat.clog_mono_right 2 (by omega)
    have h2' : Nat.clog 2 2 = 1 := by decide
    omega
  have hsq1 : 1 ≤ (Nat.clog 2 (n + 2)) ^ 2 := by nlinarith
  have hsq2 : 1 ≤ (Nat.clog 2 (Nat.clog 2 (n + 2) + 2)) ^ 2 := by nlinarith
  calc C = C * 1 * 1 := by ring
    _ ≤ C * (Nat.clog 2 (n + 2)) ^ 2 * (Nat.clog 2 (Nat.clog 2 (n + 2) + 2)) ^ 2 := by gcongr

/-- Monotone natural charge envelope matching Eppstein '92 worst-case amortized `O(log⁴ n)`
dynamic MED updates. -/
def eppsteinWorstCaseCharge (C n : ℕ) : ℕ :=
  C * (Nat.clog 2 (n + 2)) ^ 4

/-- `eppsteinWorstCaseCharge C` is monotone in `n`. -/
theorem eppsteinWorstCaseCharge_mono (C : ℕ) : Monotone (eppsteinWorstCaseCharge C) := by
  intro m n hmn
  unfold eppsteinWorstCaseCharge
  have h1 : Nat.clog 2 (m + 2) ≤ Nat.clog 2 (n + 2) := Nat.clog_mono_right 2 (by omega)
  gcongr

/-- Exponent `1 - 1 / (⌈d/2⌉ + 1) + ε` of Agarwal–Matoušek '95 dynamic MEB updates in `ℝ^d`. -/
noncomputable def agarwalMatousekExp (d : ℕ) (ε : ℝ) : ℝ :=
  1 - 1 / ((Nat.ceil ((d : ℝ) / 2) : ℝ) + 1) + ε

/-- For `d ≥ 1` and `ε > 0`, `1 / 2 + ε ≤ agarwalMatousekExp d ε`. -/
theorem half_add_eps_le_agarwalMatousekExp {d : ℕ} [NeZero d] {ε : ℝ} :
    1 / 2 + ε ≤ agarwalMatousekExp d ε := by
  unfold agarwalMatousekExp
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  have hceil1 : (1 : ℕ) ≤ Nat.ceil ((d : ℝ) / 2) := by
    rw [Nat.one_le_iff_ne_zero]
    intro h0
    have hle : (d : ℝ) / 2 ≤ 0 := by
      have := Nat.ceil_eq_zero.mp h0
      exact this
    linarith
  have hceil_r : (1 : ℝ) ≤ (Nat.ceil ((d : ℝ) / 2) : ℝ) := by exact_mod_cast hceil1
  have hdiv : 1 / ((Nat.ceil ((d : ℝ) / 2) : ℝ) + 1) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  linarith

/-- Monotone natural charge envelope matching Agarwal–Matoušek '95 dynamic MEB updates in `ℝ^d`
(`O(n ^ (1 - 1 / (⌈d/2⌉ + 1) + ε))`). -/
noncomputable def agarwalMatousekCharge (d : ℕ) (ε : ℝ) (C n : ℕ) : ℕ :=
  Nat.ceil ((C : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (agarwalMatousekExp d ε))

/-- `agarwalMatousekCharge d ε C` is monotone in `n` for `d ≥ 1` and `ε > 0`. -/
theorem agarwalMatousekCharge_mono (d : ℕ) [NeZero d] {ε : ℝ} (hε : 0 < ε) (C : ℕ) :
    Monotone (agarwalMatousekCharge d ε C) := by
  intro m n hmn
  unfold agarwalMatousekCharge
  have hexp_pos : 0 ≤ agarwalMatousekExp d ε := by
    have := half_add_eps_le_agarwalMatousekExp (d := d) (ε := ε)
    linarith
  refine Nat.ceil_mono ?_
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1) hexp_pos)
    (Nat.cast_nonneg C)

/-- For every `d ≥ 1`, `ε > 0`, `C`, and `n`, `C ≤ agarwalMatousekCharge d ε C n`. -/
theorem le_agarwalMatousekCharge (d : ℕ) [NeZero d] {ε : ℝ} (hε : 0 < ε) (C n : ℕ) :
    C ≤ agarwalMatousekCharge d ε C n := by
  unfold agarwalMatousekCharge
  have hexp : 0 ≤ agarwalMatousekExp d ε := by
    have := half_add_eps_le_agarwalMatousekExp (d := d) (ε := ε)
    linarith
  have hpow : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ agarwalMatousekExp d ε :=
    Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n + 1)) hexp
  have hle : (C : ℝ) ≤ (C : ℝ) * ((n + 1 : ℕ) : ℝ) ^ agarwalMatousekExp d ε := by
    have := mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg (α := ℝ) C)
    linarith
  exact_mod_cast hle.trans (Nat.le_ceil _)

/-- Helper: for `n ≥ 21`, `Nat.clog 2 (n + 2) ≤ 3 * Real.log n`. -/
private theorem clog_add_two_le_three_log (n : ℕ) (hn : 21 ≤ n) :
    (Nat.clog 2 (n + 2) : ℝ) ≤ 3 * Real.log n := by
  have h1 := nat_clog_two_le (n + 2) (by omega)
  have h3 := (three_lt_log_and_one_lt_log_log n hn).1
  have hle2 : ((n + 2 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
    have : (21 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    push_cast; linarith
  have hlog_add : Real.log ((n + 2 : ℕ) : ℝ) ≤ Real.log (n : ℝ) + 1 := by
    calc Real.log ((n + 2 : ℕ) : ℝ)
        ≤ Real.log (2 * (n : ℝ)) := Real.log_le_log (by positivity) hle2
      _ = Real.log 2 + Real.log (n : ℝ) := Real.log_mul (by norm_num) (by positivity)
      _ ≤ 1 + Real.log (n : ℝ) := by
          have : Real.log 2 < 1 := by
            rw [Real.log_lt_iff_lt_exp (by norm_num)]
            have := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
            linarith
          linarith
      _ = Real.log (n : ℝ) + 1 := by ring
  linarith

/-- Helper: for `n ≥ 21`, `Nat.clog 2 (Nat.clog 2 (n + 2) + 2) ≤ 7 * Real.log (Real.log n)`. -/
private theorem clog_clog_le_seven_log_log (n : ℕ) (hn : 21 ≤ n) :
    (Nat.clog 2 (Nat.clog 2 (n + 2) + 2) : ℝ) ≤ 7 * Real.log (Real.log n) := by
  have h3 := (three_lt_log_and_one_lt_log_log n hn).1
  have hll := (three_lt_log_and_one_lt_log_log n hn).2
  have h1 := nat_clog_two_le (Nat.clog 2 (n + 2) + 2) (by omega)
  have hinner : ((Nat.clog 2 (n + 2) + 2 : ℕ) : ℝ) ≤ 4 * Real.log n := by
    have hcl := clog_add_two_le_three_log n hn
    push_cast
    linarith
  have hlog4 : Real.log 4 < 2 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have hexp1 : 2 < Real.exp 1 := by
      have := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
      linarith
    have h2 : Real.exp 2 = (Real.exp 1) ^ 2 := by
      rw [← Real.exp_nat_mul]; norm_num
    nlinarith
  have hlog_in : Real.log ((Nat.clog 2 (n + 2) + 2 : ℕ) : ℝ) ≤ 2 + Real.log (Real.log n) := by
    calc Real.log ((Nat.clog 2 (n + 2) + 2 : ℕ) : ℝ)
        ≤ Real.log (4 * Real.log n) := Real.log_le_log (by positivity) hinner
      _ = Real.log 4 + Real.log (Real.log n) := Real.log_mul (by norm_num) (by linarith)
      _ ≤ 2 + Real.log (Real.log n) := by linarith
  linarith

/-! ### Theorem 1 (, `main.tex:217–219`) -/

/-- Asymptotic `O(n log² n log² log n)` envelope for `budgetTwo` under Eppstein '92 expected
amortized dynamic MED charges. -/
theorem budgetTwo_expected_isBigO (C : ℕ) :
    (fun n : ℕ ↦ (budgetTwo 2 (C * (n + 1)) (eppsteinExpectedCharge C n) C n : ℝ)) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) * (Real.log n) ^ 2 * (Real.log (Real.log n)) ^ 2) := by
  refine IsBigO.of_bound ((4000 * C + 100 : ℕ) : ℝ) ?_
  filter_upwards [eventually_ge_atTop 21] with n hn
  have hlog := (three_lt_log_and_one_lt_log_log n hn).1
  have hll := (three_lt_log_and_one_lt_log_log n hn).2
  have hcl := clog_add_two_le_three_log n hn
  have hcl2 := clog_clog_le_seven_log_log n hn
  have hcl0 := nat_clog_two_le n (by omega)
  have hn_r : (21 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnn_g : 0 ≤ (n : ℝ) * (Real.log n) ^ 2 * (Real.log (Real.log n)) ^ 2 := by positivity
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hnn_g]
  set L : ℝ := Real.log n
  set LL : ℝ := Real.log (Real.log n)
  have hL2 : 1 ≤ L ^ 2 := by nlinarith
  have hLL2 : 1 ≤ LL ^ 2 := by nlinarith
  have hL_le : L ≤ L ^ 2 * LL ^ 2 := by nlinarith
  have h1_le : 1 ≤ L ^ 2 * LL ^ 2 := by nlinarith
  have hC_nn : (0 : ℝ) ≤ (C : ℝ) := Nat.cast_nonneg C
  have hdyn_r : (eppsteinExpectedCharge C n : ℝ) ≤ 441 * (C : ℝ) * L ^ 2 * LL ^ 2 := by
    unfold eppsteinExpectedCharge
    push_cast
    have hsq1 : (Nat.clog 2 (n + 2) : ℝ) ^ 2 ≤ (3 * L) ^ 2 := by gcongr
    have hsq2 : (Nat.clog 2 (Nat.clog 2 (n + 2) + 2) : ℝ) ^ 2 ≤ (7 * LL) ^ 2 := by gcongr
    have hmul := mul_le_mul hsq1 hsq2 (by positivity) (by positivity)
    have hC_mul := mul_le_mul_of_nonneg_left hmul hC_nn
    linarith
  have hf_eq : (budgetTwo 2 (C * (n + 1)) (eppsteinExpectedCharge C n) C n : ℝ) =
      2 * ((C : ℝ) * ((n : ℝ) + 1)) +
      9 * (n : ℝ) * (eppsteinExpectedCharge C n : ℝ) +
      3 * ((n : ℝ) * (Nat.clog 2 n : ℝ) + 2 * (n : ℝ) + 2) * (C : ℝ) := by
    simp only [budgetTwo]
    push_cast
    ring
  rw [hf_eq]
  have hterm1 : 2 * ((C : ℝ) * ((n : ℝ) + 1)) ≤ 4 * (C : ℝ) * (n : ℝ) * L ^ 2 * LL ^ 2 := by
    have hsub : 2 * ((n : ℝ) + 1) ≤ 4 * ((n : ℝ) * L ^ 2 * LL ^ 2) := by nlinarith
    have := mul_le_mul_of_nonneg_left hsub hC_nn
    linarith
  have hterm2 : 9 * (n : ℝ) * (eppsteinExpectedCharge C n : ℝ) ≤
      3969 * (C : ℝ) * (n : ℝ) * L ^ 2 * LL ^ 2 := by
    have := mul_le_mul_of_nonneg_left hdyn_r (by positivity : 0 ≤ 9 * (n : ℝ))
    linarith
  have hterm3 : 3 * ((n : ℝ) * (Nat.clog 2 n : ℝ) + 2 * (n : ℝ) + 2) * (C : ℝ) ≤
      18 * (C : ℝ) * (n : ℝ) * L ^ 2 * LL ^ 2 := by
    have hsub :
        (n : ℝ) * (Nat.clog 2 n : ℝ) + 2 * (n : ℝ) + 2 ≤ 6 * (n : ℝ) * L ^ 2 * LL ^ 2 := by
      have hnc : (n : ℝ) * (Nat.clog 2 n : ℝ) ≤ (n : ℝ) * (2 * L + 1) :=
        mul_le_mul_of_nonneg_left hcl0 (by positivity)
      nlinarith
    have := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsub (by norm_num : (0 : ℝ) ≤ 3)) hC_nn
    linarith
  push_cast
  have hCg : 0 ≤ (C : ℝ) * ((n : ℝ) * L ^ 2 * LL ^ 2) := mul_nonneg hC_nn hnn_g
  linarith

/-- **Theorem 1 — Expected time (, `main.tex:217–219`)**:
for planar 2-MinSumRadius with `O(n)` static MED (`Megiddo '83`), `O(log² n log² log n)` dynamic
MED updates (`Eppstein '92`), and `O(1)` comparisons/queries, **Algorithm 1** computes an optimal
2-MinSumRadius clustering with monotone total cost `f n = O(n log² n log² log n)`. -/
theorem thm_k2_expected (C : ℕ) :
    ∃ f : ℕ → ℕ, Monotone f ∧
      (fun n : ℕ ↦ (f n : ℝ)) =O[atTop]
        (fun n : ℕ ↦ (n : ℝ) * (Real.log n) ^ 2 * (Real.log (Real.log n)) ^ 2) ∧
      ∀ (P : Finset (Point 2)) (charge : MEBState 2 → MinSumRadiusOp 2 → ℕ),
        ChargeBoundedBy P charge (C * (P.card + 1)) (eppsteinExpectedCharge C P.card) C →
        (minSumRadiusSpec 2).CostHoare charge (· = (∅, ∅)) (twoMinSumRadiusClient P)
          (fun sol _ ↦ IsOptimalClustering P sol) (fun _ ↦ f P.card) := by
  refine ⟨fun n ↦ budgetTwo 2 (C * (n + 1)) (eppsteinExpectedCharge C n) C n, ?_,
    budgetTwo_expected_isBigO C, fun P charge hB ↦ costHoare_twoMinSumRadius P charge hB⟩
  intro m n hmn
  exact budgetTwo_mono (Nat.mul_le_mul_left C (by omega))
    (eppsteinExpectedCharge_mono C hmn) le_rfl hmn

/-- Asymptotic `O(n log⁴ n)` envelope for `budgetTwo` under Eppstein '92 worst-case amortized
dynamic MED charges. -/
theorem budgetTwo_worstCase_isBigO (C : ℕ) :
    (fun n : ℕ ↦ (budgetTwo 2 (C * (n + 1)) (eppsteinWorstCaseCharge C n) C n : ℝ)) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) * (Real.log n) ^ 4) := by
  refine IsBigO.of_bound ((800 * C + 100 : ℕ) : ℝ) ?_
  filter_upwards [eventually_ge_atTop 21] with n hn
  have hlog := (three_lt_log_and_one_lt_log_log n hn).1
  have hcl := clog_add_two_le_three_log n hn
  have hcl0 := nat_clog_two_le n (by omega)
  have hn_r : (21 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnn_g : 0 ≤ (n : ℝ) * (Real.log n) ^ 4 := by positivity
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hnn_g]
  set L : ℝ := Real.log n
  have hC_nn : (0 : ℝ) ≤ (C : ℝ) := Nat.cast_nonneg C
  have hL4 : 1 ≤ L ^ 4 := one_le_pow₀ (by linarith)
  have hL_le : L ≤ L ^ 4 := by
    have hL3 : 1 ≤ L ^ 3 := one_le_pow₀ (by linarith)
    nlinarith [show L ^ 4 = L * L ^ 3 by ring]
  have hdyn_r : (eppsteinWorstCaseCharge C n : ℝ) ≤ 81 * (C : ℝ) * L ^ 4 := by
    unfold eppsteinWorstCaseCharge
    push_cast
    have hpow4 : (Nat.clog 2 (n + 2) : ℝ) ^ 4 ≤ (3 * L) ^ 4 := by
      gcongr
    have := mul_le_mul_of_nonneg_left hpow4 hC_nn
    linarith
  have hf_eq : (budgetTwo 2 (C * (n + 1)) (eppsteinWorstCaseCharge C n) C n : ℝ) =
      2 * ((C : ℝ) * ((n : ℝ) + 1)) +
      9 * (n : ℝ) * (eppsteinWorstCaseCharge C n : ℝ) +
      3 * ((n : ℝ) * (Nat.clog 2 n : ℝ) + 2 * (n : ℝ) + 2) * (C : ℝ) := by
    simp only [budgetTwo]; push_cast; ring
  rw [hf_eq]
  have hterm1 : 2 * ((C : ℝ) * ((n : ℝ) + 1)) ≤ 4 * (C : ℝ) * (n : ℝ) * L ^ 4 := by
    have hsub : 2 * ((n : ℝ) + 1) ≤ 4 * ((n : ℝ) * L ^ 4) := by nlinarith
    have := mul_le_mul_of_nonneg_left hsub hC_nn
    linarith
  have hterm2 : 9 * (n : ℝ) * (eppsteinWorstCaseCharge C n : ℝ) ≤
      729 * (C : ℝ) * (n : ℝ) * L ^ 4 := by
    have := mul_le_mul_of_nonneg_left hdyn_r (by positivity : 0 ≤ 9 * (n : ℝ))
    linarith
  have hterm3 : 3 * ((n : ℝ) * (Nat.clog 2 n : ℝ) + 2 * (n : ℝ) + 2) * (C : ℝ) ≤
      18 * (C : ℝ) * (n : ℝ) * L ^ 4 := by
    have hsub : (n : ℝ) * (Nat.clog 2 n : ℝ) + 2 * (n : ℝ) + 2 ≤ 6 * (n : ℝ) * L ^ 4 := by
      have hnc : (n : ℝ) * (Nat.clog 2 n : ℝ) ≤ (n : ℝ) * (2 * L + 1) :=
        mul_le_mul_of_nonneg_left hcl0 (by positivity)
      nlinarith
    have := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsub (by norm_num : (0 : ℝ) ≤ 3)) hC_nn
    linarith
  push_cast
  have hCg : 0 ≤ (C : ℝ) * ((n : ℝ) * L ^ 4) := mul_nonneg hC_nn hnn_g
  linarith

/-- **Theorem 1 — Worst-case time (, `main.tex:217–219`)**:
with `O(n)` static MED and `O(log⁴ n)` worst-case dynamic MED updates (`Eppstein '92`),
**Algorithm 1** computes an optimal planar 2-MinSumRadius clustering with monotone total cost
`f n = O(n log⁴ n)`. -/
theorem thm_k2_worstCase (C : ℕ) :
    ∃ f : ℕ → ℕ, Monotone f ∧
      (fun n : ℕ ↦ (f n : ℝ)) =O[atTop] (fun n : ℕ ↦ (n : ℝ) * (Real.log n) ^ 4) ∧
      ∀ (P : Finset (Point 2)) (charge : MEBState 2 → MinSumRadiusOp 2 → ℕ),
        ChargeBoundedBy P charge (C * (P.card + 1)) (eppsteinWorstCaseCharge C P.card) C →
        (minSumRadiusSpec 2).CostHoare charge (· = (∅, ∅)) (twoMinSumRadiusClient P)
          (fun sol _ ↦ IsOptimalClustering P sol) (fun _ ↦ f P.card) := by
  refine ⟨fun n ↦ budgetTwo 2 (C * (n + 1)) (eppsteinWorstCaseCharge C n) C n, ?_,
    budgetTwo_worstCase_isBigO C, fun P charge hB ↦ costHoare_twoMinSumRadius P charge hB⟩
  intro m n hmn
  exact budgetTwo_mono (Nat.mul_le_mul_left C (by omega))
    (eppsteinWorstCaseCharge_mono C hmn) le_rfl hmn

/-- `Cslib.CostIsBigO` export of **Theorem 1** (expected time). -/
theorem thm_k2_costIsBigO_expected (C : ℕ) :
    Cslib.CostIsBigO atTop
      (fun n : ℕ ↦ (n : ℝ) * (Real.log n) ^ 2 * (Real.log (Real.log n)) ^ 2)
      (fun P : Finset (Point 2) ↦ P.card)
      (fun P ↦ budgetTwo 2 (C * (P.card + 1)) (eppsteinExpectedCharge C P.card) C P.card) := by
  refine Cslib.CostIsBigO.of_le_nat (F := fun n ↦
    budgetTwo 2 (C * (n + 1)) (eppsteinExpectedCharge C n) C n) ?_
    (budgetTwo_expected_isBigO C) (fun _ ↦ le_rfl)
  intro m n hmn
  exact budgetTwo_mono (Nat.mul_le_mul_left C (by omega))
    (eppsteinExpectedCharge_mono C hmn) le_rfl hmn

/-- `Cslib.CostIsBigO` export of **Theorem 1** (worst-case time). -/
theorem thm_k2_costIsBigO_worstCase (C : ℕ) :
    Cslib.CostIsBigO atTop (fun n : ℕ ↦ (n : ℝ) * (Real.log n) ^ 4)
      (fun P : Finset (Point 2) ↦ P.card)
      (fun P ↦ budgetTwo 2 (C * (P.card + 1)) (eppsteinWorstCaseCharge C P.card) C P.card) := by
  refine Cslib.CostIsBigO.of_le_nat (F := fun n ↦
    budgetTwo 2 (C * (n + 1)) (eppsteinWorstCaseCharge C n) C n) ?_
    (budgetTwo_worstCase_isBigO C) (fun _ ↦ le_rfl)
  intro m n hmn
  exact budgetTwo_mono (Nat.mul_le_mul_left C (by omega))
    (eppsteinWorstCaseCharge_mono C hmn) le_rfl hmn

/-! ### Theorem 2 (`main.tex:345–347`) -/

/-- Asymptotic `O(n ^ (2 - 1 / (⌈d/2⌉ + 1) + ε))` envelope for `budgetTwo` in `ℝ^d` under
Agarwal–Matoušek '95 dynamic MEB charges. -/
theorem budgetTwo_Rd_isBigO (d : ℕ) [NeZero d] (ε : ℝ) (hε : 0 < ε) (C : ℕ) :
    (fun n : ℕ ↦ (budgetTwo d (C * (n + 1)) (agarwalMatousekCharge d ε C n) C n : ℝ)) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (2 - 1 / ((Nat.ceil ((d : ℝ) / 2) : ℝ) + 1) + ε)) := by
  set α : ℝ := agarwalMatousekExp d ε
  have hα_ge : 1 / 2 + ε ≤ α := half_add_eps_le_agarwalMatousekExp
  have hα_pos : 0 < α := by linarith
  have hexp_eq : 2 - 1 / ((Nat.ceil ((d : ℝ) / 2) : ℝ) + 1) + ε = 1 + α := by
    unfold α agarwalMatousekExp; ring
  rw [hexp_eq]
  -- `Real.log n = o(n ^ (1/2))` implies eventually `Real.log n ≤ n ^ (1/2) ≤ n ^ α`
  have hlog_ev : ∀ᶠ n : ℕ in atTop, Real.log (n : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
    have hlo := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp_tendsto
      tendsto_natCast_atTop_atTop
    have hbound := hlo.bound (by norm_num : (0 : ℝ) < 1)
    filter_upwards [hbound, eventually_ge_atTop 2] with n hbn hn2
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    rw [Function.comp_apply, Function.comp_apply, Real.norm_of_nonneg hlog_nn,
      Real.norm_of_nonneg (by positivity), one_mul] at hbn
    exact hbn
  refine IsBigO.of_bound ((3 * (d + 1) * ((C : ℝ) * (2 : ℝ) ^ α + 1) +
      4 * (C : ℝ) + 12 * (d + 1) * (C : ℝ)) + 1) ?_
  filter_upwards [hlog_ev, eventually_ge_atTop 2] with n hlogn hn2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have h1_le_nα : (1 : ℝ) ≤ (n : ℝ) ^ α := Real.one_le_rpow hn_ge1 hα_pos.le
  have hhalf_le_nα : (n : ℝ) ^ (1 / 2 : ℝ) ≤ (n : ℝ) ^ α :=
    Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith)
  have hlog_le_nα : Real.log (n : ℝ) ≤ (n : ℝ) ^ α := hlogn.trans hhalf_le_nα
  have hrpow_split : (n : ℝ) ^ (1 + α) = (n : ℝ) * (n : ℝ) ^ α := by
    rw [Real.rpow_add hn_pos, Real.rpow_one]
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity), hrpow_split]
  have hceil_le : (agarwalMatousekCharge d ε C n : ℝ) ≤
      ((C : ℝ) * (2 : ℝ) ^ α + 1) * (n : ℝ) ^ α := by
    unfold agarwalMatousekCharge
    have h1 := (Nat.ceil_lt_add_one (by positivity :
      0 ≤ (C : ℝ) * ((n + 1 : ℕ) : ℝ) ^ α)).le
    have hn1_le : ((n + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by push_cast; linarith
    have hrpow_le : ((n + 1 : ℕ) : ℝ) ^ α ≤ (2 : ℝ) ^ α * (n : ℝ) ^ α := by
      calc ((n + 1 : ℕ) : ℝ) ^ α
          ≤ (2 * (n : ℝ)) ^ α := Real.rpow_le_rpow (by positivity) hn1_le hα_pos.le
        _ = (2 : ℝ) ^ α * (n : ℝ) ^ α := Real.mul_rpow (by norm_num) hn_pos.le
    have hmul := mul_le_mul_of_nonneg_left hrpow_le (Nat.cast_nonneg C)
    nlinarith
  have hcl0 := nat_clog_two_le n hn2
  have hf_eq : (budgetTwo d (C * (n + 1)) (agarwalMatousekCharge d ε C n) C n : ℝ) =
      2 * ((C : ℝ) * ((n : ℝ) + 1)) +
      3 * ((d : ℝ) + 1) * (n : ℝ) * (agarwalMatousekCharge d ε C n : ℝ) +
      ((d : ℝ) + 1) * ((n : ℝ) * (Nat.clog 2 n : ℝ) + 2 * (n : ℝ) + 2) * (C : ℝ) := by
    simp only [budgetTwo]; push_cast; ring
  rw [hf_eq]
  have hC_nn : (0 : ℝ) ≤ (C : ℝ) := Nat.cast_nonneg C
  have hterm1 : 2 * ((C : ℝ) * ((n : ℝ) + 1)) ≤ 4 * (C : ℝ) * ((n : ℝ) * (n : ℝ) ^ α) := by
    have hsub : 2 * ((n : ℝ) + 1) ≤ 4 * ((n : ℝ) * (n : ℝ) ^ α) := by nlinarith
    have := mul_le_mul_of_nonneg_left hsub hC_nn
    linarith
  have hterm2 : 3 * ((d : ℝ) + 1) * (n : ℝ) * (agarwalMatousekCharge d ε C n : ℝ) ≤
      3 * ((d : ℝ) + 1) * ((C : ℝ) * (2 : ℝ) ^ α + 1) * ((n : ℝ) * (n : ℝ) ^ α) := by
    have := mul_le_mul_of_nonneg_left hceil_le (by positivity : 0 ≤ 3 * ((d : ℝ) + 1) * (n : ℝ))
    linarith
  have hterm3 : ((d : ℝ) + 1) * ((n : ℝ) * (Nat.clog 2 n : ℝ) + 2 * (n : ℝ) + 2) * (C : ℝ) ≤
      12 * ((d : ℝ) + 1) * (C : ℝ) * ((n : ℝ) * (n : ℝ) ^ α) := by
    have hsub : (n : ℝ) * (Nat.clog 2 n : ℝ) + 2 * (n : ℝ) + 2 ≤
        12 * ((n : ℝ) * (n : ℝ) ^ α) := by
      have hnc : (n : ℝ) * (Nat.clog 2 n : ℝ) ≤ (n : ℝ) * (2 * Real.log n + 1) :=
        mul_le_mul_of_nonneg_left hcl0 hn_pos.le
      nlinarith
    have := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsub (by positivity : 0 ≤ ((d : ℝ) + 1))) (Nat.cast_nonneg C)
    linarith
  have hpos_prod : 0 ≤ (n : ℝ) * (n : ℝ) ^ α := by positivity
  nlinarith

/-- **Theorem 2 (`main.tex:345–347`)**:
for any constant dimension `d ≥ 1` and `ε > 0`, with `O(n)` static MEB (`Megiddo '83 / Welzl '91`)
and `O(n ^ (1 - 1 / (⌈d/2⌉ + 1) + ε))` dynamic MEB updates (`Agarwal–Matoušek '95`),
**Algorithm 1** computes an optimal 2-MinSumRadius clustering of `P ⊂ ℝ^d` with monotone total cost
`f n = O(n ^ (2 - 1 / (⌈d/2⌉ + 1) + ε))`. -/
theorem thm_k2_Rd (d : ℕ) [NeZero d] (ε : ℝ) (hε : 0 < ε) (C : ℕ) :
    ∃ f : ℕ → ℕ, Monotone f ∧
      (fun n : ℕ ↦ (f n : ℝ)) =O[atTop]
        (fun n : ℕ ↦ (n : ℝ) ^ (2 - 1 / ((Nat.ceil ((d : ℝ) / 2) : ℝ) + 1) + ε)) ∧
      ∀ (P : Finset (Point d)) (charge : MEBState d → MinSumRadiusOp d → ℕ),
        ChargeBoundedBy P charge (C * (P.card + 1)) (agarwalMatousekCharge d ε C P.card) C →
        (minSumRadiusSpec d).CostHoare charge (· = (∅, ∅)) (twoMinSumRadiusClient P)
          (fun sol _ ↦ IsOptimalClustering P sol) (fun _ ↦ f P.card) := by
  refine ⟨fun n ↦ budgetTwo d (C * (n + 1)) (agarwalMatousekCharge d ε C n) C n, ?_,
    budgetTwo_Rd_isBigO d ε hε C, fun P charge hB ↦ costHoare_twoMinSumRadius P charge hB⟩
  intro m n hmn
  exact budgetTwo_mono (Nat.mul_le_mul_left C (by omega))
    (agarwalMatousekCharge_mono d hε C hmn) le_rfl hmn

/-- `Cslib.CostIsBigO` export of **Theorem 2** (`main.tex:345–347`). -/
theorem thm_k2_Rd_costIsBigO (d : ℕ) [NeZero d] (ε : ℝ) (hε : 0 < ε) (C : ℕ) :
    Cslib.CostIsBigO atTop
      (fun n : ℕ ↦ (n : ℝ) ^ (2 - 1 / ((Nat.ceil ((d : ℝ) / 2) : ℝ) + 1) + ε))
      (fun P : Finset (Point d) ↦ P.card)
      (fun P ↦ budgetTwo d (C * (P.card + 1)) (agarwalMatousekCharge d ε C P.card) C P.card) := by
  refine Cslib.CostIsBigO.of_le_nat (F := fun n ↦
    budgetTwo d (C * (n + 1)) (agarwalMatousekCharge d ε C n) C n) ?_
    (budgetTwo_Rd_isBigO d ε hε C) (fun _ ↦ le_rfl)
  intro m n hmn
  exact budgetTwo_mono (Nat.mul_le_mul_left C (by omega))
    (agarwalMatousekCharge_mono d hε C hmn) le_rfl hmn

/-! ### Theorem 3 (, `main.tex:412–414`) -/

/-- Asymptotic `O(n² log² n log² log n)` envelope for `budgetThree` under Eppstein '92 expected
amortized dynamic MED charges. -/
theorem budgetThree_expected_isBigO (C : ℕ) :
    (fun n : ℕ ↦ (budgetThree (C * (n + 1)) (eppsteinExpectedCharge C n) C n : ℝ)) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ 2 * (Real.log n) ^ 2 * (Real.log (Real.log n)) ^ 2) := by
  refine IsBigO.of_bound ((60000 * C + 1000 : ℕ) : ℝ) ?_
  filter_upwards [eventually_ge_atTop 21] with n hn
  have hlog := (three_lt_log_and_one_lt_log_log n hn).1
  have hll := (three_lt_log_and_one_lt_log_log n hn).2
  have hcl := clog_add_two_le_three_log n hn
  have hcl2 := clog_clog_le_seven_log_log n hn
  have hcl0 := nat_clog_two_le n (by omega)
  have hn_r : (21 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnn_g : 0 ≤ (n : ℝ) ^ 2 * (Real.log n) ^ 2 * (Real.log (Real.log n)) ^ 2 := by positivity
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hnn_g]
  set L : ℝ := Real.log n
  set LL : ℝ := Real.log (Real.log n)
  have hL2 : 1 ≤ L ^ 2 := by nlinarith
  have hLL2 : 1 ≤ LL ^ 2 := by nlinarith
  have h1_le : 1 ≤ L ^ 2 * LL ^ 2 := by nlinarith
  have hL_le : L ≤ L ^ 2 * LL ^ 2 := by nlinarith
  have hn_le_n2 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  have h1_le_n2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  have hC_nn : (0 : ℝ) ≤ (C : ℝ) := Nat.cast_nonneg C
  have hdyn_r : (eppsteinExpectedCharge C n : ℝ) ≤ 441 * (C : ℝ) * L ^ 2 * LL ^ 2 := by
    unfold eppsteinExpectedCharge
    push_cast
    have hsq1 : (Nat.clog 2 (n + 2) : ℝ) ^ 2 ≤ (3 * L) ^ 2 := by gcongr
    have hsq2 : (Nat.clog 2 (Nat.clog 2 (n + 2) + 2) : ℝ) ^ 2 ≤ (7 * LL) ^ 2 := by gcongr
    have hmul := mul_le_mul hsq1 hsq2 (by positivity) (by positivity)
    have hC_mul := mul_le_mul_of_nonneg_left hmul hC_nn
    linarith
  have hf_eq : (budgetThree (C * (n + 1)) (eppsteinExpectedCharge C n) C n : ℝ) =
      (18 * (n : ℝ) + 21) * ((C : ℝ) * ((n : ℝ) + 1)) +
      (54 * (n : ℝ) ^ 2 + 63 * (n : ℝ)) * (eppsteinExpectedCharge C n : ℝ) +
      ((18 * (n : ℝ) + 24) * ((n : ℝ) * (Nat.clog 2 n : ℝ)) +
        36 * (n : ℝ) ^ 2 + 90 * (n : ℝ) + 54) * (C : ℝ) := by
    simp only [budgetThree]; push_cast; ring
  rw [hf_eq]
  have hterm1 : (18 * (n : ℝ) + 21) * ((C : ℝ) * ((n : ℝ) + 1)) ≤
      100 * (C : ℝ) * ((n : ℝ) ^ 2 * L ^ 2 * LL ^ 2) := by
    have hsub : (18 * (n : ℝ) + 21) * ((n : ℝ) + 1) ≤ 100 * ((n : ℝ) ^ 2 * L ^ 2 * LL ^ 2) := by
      have h1 : (18 * (n : ℝ) + 21) * ((n : ℝ) + 1) ≤ 100 * (n : ℝ) ^ 2 := by nlinarith
      nlinarith
    have := mul_le_mul_of_nonneg_left hsub hC_nn
    linarith
  have hterm2 : (54 * (n : ℝ) ^ 2 + 63 * (n : ℝ)) * (eppsteinExpectedCharge C n : ℝ) ≤
      52000 * (C : ℝ) * ((n : ℝ) ^ 2 * L ^ 2 * LL ^ 2) := by
    have hcoeff : 54 * (n : ℝ) ^ 2 + 63 * (n : ℝ) ≤ 117 * (n : ℝ) ^ 2 := by nlinarith
    have hmul := mul_le_mul hcoeff hdyn_r (Nat.cast_nonneg _) (by positivity)
    have hCg : 0 ≤ (C : ℝ) * ((n : ℝ) ^ 2 * L ^ 2 * LL ^ 2) := mul_nonneg hC_nn hnn_g
    linarith
  have hterm3 : ((18 * (n : ℝ) + 24) * ((n : ℝ) * (Nat.clog 2 n : ℝ)) +
        36 * (n : ℝ) ^ 2 + 90 * (n : ℝ) + 54) * (C : ℝ) ≤
      350 * (C : ℝ) * ((n : ℝ) ^ 2 * L ^ 2 * LL ^ 2) := by
    have hnc : (18 * (n : ℝ) + 24) * ((n : ℝ) * (Nat.clog 2 n : ℝ)) ≤
        (42 * (n : ℝ)) * ((n : ℝ) * (2 * L + 1)) := by
      refine mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left hcl0 (by positivity))
        (by positivity) (by positivity)
    have hsub : (18 * (n : ℝ) + 24) * ((n : ℝ) * (Nat.clog 2 n : ℝ)) +
        36 * (n : ℝ) ^ 2 + 90 * (n : ℝ) + 54 ≤ 350 * ((n : ℝ) ^ 2 * L ^ 2 * LL ^ 2) := by
      have h1 : (42 * (n : ℝ)) * ((n : ℝ) * (2 * L + 1)) ≤
          126 * ((n : ℝ) ^ 2 * L ^ 2 * LL ^ 2) := by nlinarith
      nlinarith
    have := mul_le_mul_of_nonneg_right hsub hC_nn
    linarith
  push_cast
  have hCg : 0 ≤ (C : ℝ) * ((n : ℝ) ^ 2 * L ^ 2 * LL ^ 2) := mul_nonneg hC_nn hnn_g
  linarith

/-- **Theorem 3 — Expected time (, `main.tex:412–414`)**:
for planar 3-MinSumRadius with `O(n)` static MED (`Megiddo '83`), `O(log² n log² log n)` dynamic
MED updates (`Eppstein '92`), and `O(1)` comparisons/queries, repaired **Algorithm 2**
(`threeMinSumRadiusClient`) computes an optimal 3-MinSumRadius clustering with monotone total cost
`f n = O(n² log² n log² log n)`. -/
theorem thm_k3_expected (C : ℕ) :
    ∃ f : ℕ → ℕ, Monotone f ∧
      (fun n : ℕ ↦ (f n : ℝ)) =O[atTop]
        (fun n : ℕ ↦ (n : ℝ) ^ 2 * (Real.log n) ^ 2 * (Real.log (Real.log n)) ^ 2) ∧
      ∀ (P : Finset (Point 2)) (charge : MEBState 2 → MinSumRadiusOp 2 → ℕ),
        ChargeBoundedBy P charge (C * (P.card + 1)) (eppsteinExpectedCharge C P.card) C →
        (minSumRadiusSpec 2).CostHoare charge (· = (∅, ∅)) (threeMinSumRadiusClient P)
          (fun sol _ ↦ IsOptimalClustering P sol) (fun _ ↦ f P.card) := by
  refine ⟨fun n ↦ budgetThree (C * (n + 1)) (eppsteinExpectedCharge C n) C n, ?_,
    budgetThree_expected_isBigO C, fun P charge hB ↦ costHoare_threeMinSumRadius P charge hB⟩
  intro m n hmn
  exact budgetThree_mono (Nat.mul_le_mul_left C (by omega))
    (eppsteinExpectedCharge_mono C hmn) le_rfl hmn

/-- Asymptotic `O(n² log⁴ n)` envelope for `budgetThree` under Eppstein '92 worst-case amortized
dynamic MED charges. -/
theorem budgetThree_worstCase_isBigO (C : ℕ) :
    (fun n : ℕ ↦ (budgetThree (C * (n + 1)) (eppsteinWorstCaseCharge C n) C n : ℝ)) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ 2 * (Real.log n) ^ 4) := by
  refine IsBigO.of_bound ((12000 * C + 1000 : ℕ) : ℝ) ?_
  filter_upwards [eventually_ge_atTop 21] with n hn
  have hlog := (three_lt_log_and_one_lt_log_log n hn).1
  have hcl := clog_add_two_le_three_log n hn
  have hcl0 := nat_clog_two_le n (by omega)
  have hn_r : (21 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnn_g : 0 ≤ (n : ℝ) ^ 2 * (Real.log n) ^ 4 := by positivity
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hnn_g]
  set L : ℝ := Real.log n
  have hC_nn : (0 : ℝ) ≤ (C : ℝ) := Nat.cast_nonneg C
  have hL4 : 1 ≤ L ^ 4 := one_le_pow₀ (by linarith)
  have hL_le : L ≤ L ^ 4 := by
    have hL3 : 1 ≤ L ^ 3 := one_le_pow₀ (by linarith)
    nlinarith [show L ^ 4 = L * L ^ 3 by ring]
  have hn_le_n2 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  have h1_le_n2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  have hdyn_r : (eppsteinWorstCaseCharge C n : ℝ) ≤ 81 * (C : ℝ) * L ^ 4 := by
    unfold eppsteinWorstCaseCharge
    push_cast
    have hpow4 : (Nat.clog 2 (n + 2) : ℝ) ^ 4 ≤ (3 * L) ^ 4 := by gcongr
    have := mul_le_mul_of_nonneg_left hpow4 hC_nn
    linarith
  have hf_eq : (budgetThree (C * (n + 1)) (eppsteinWorstCaseCharge C n) C n : ℝ) =
      (18 * (n : ℝ) + 21) * ((C : ℝ) * ((n : ℝ) + 1)) +
      (54 * (n : ℝ) ^ 2 + 63 * (n : ℝ)) * (eppsteinWorstCaseCharge C n : ℝ) +
      ((18 * (n : ℝ) + 24) * ((n : ℝ) * (Nat.clog 2 n : ℝ)) +
        36 * (n : ℝ) ^ 2 + 90 * (n : ℝ) + 54) * (C : ℝ) := by
    simp only [budgetThree]; push_cast; ring
  rw [hf_eq]
  have hterm1 : (18 * (n : ℝ) + 21) * ((C : ℝ) * ((n : ℝ) + 1)) ≤
      100 * (C : ℝ) * ((n : ℝ) ^ 2 * L ^ 4) := by
    have hsub : (18 * (n : ℝ) + 21) * ((n : ℝ) + 1) ≤ 100 * ((n : ℝ) ^ 2 * L ^ 4) := by
      have h1 : (18 * (n : ℝ) + 21) * ((n : ℝ) + 1) ≤ 100 * (n : ℝ) ^ 2 := by nlinarith
      nlinarith
    have := mul_le_mul_of_nonneg_left hsub hC_nn
    linarith
  have hterm2 : (54 * (n : ℝ) ^ 2 + 63 * (n : ℝ)) * (eppsteinWorstCaseCharge C n : ℝ) ≤
      10000 * (C : ℝ) * ((n : ℝ) ^ 2 * L ^ 4) := by
    have hcoeff : 54 * (n : ℝ) ^ 2 + 63 * (n : ℝ) ≤ 117 * (n : ℝ) ^ 2 := by nlinarith
    have := mul_le_mul hcoeff hdyn_r (Nat.cast_nonneg _) (by positivity)
    have hCg : 0 ≤ (C : ℝ) * ((n : ℝ) ^ 2 * L ^ 4) := mul_nonneg hC_nn hnn_g
    linarith
  have hterm3 : ((18 * (n : ℝ) + 24) * ((n : ℝ) * (Nat.clog 2 n : ℝ)) +
        36 * (n : ℝ) ^ 2 + 90 * (n : ℝ) + 54) * (C : ℝ) ≤
      350 * (C : ℝ) * ((n : ℝ) ^ 2 * L ^ 4) := by
    have hnc : (18 * (n : ℝ) + 24) * ((n : ℝ) * (Nat.clog 2 n : ℝ)) ≤
        (42 * (n : ℝ)) * ((n : ℝ) * (2 * L + 1)) := by
      refine mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left hcl0 (by positivity))
        (by positivity) (by positivity)
    have hsub : (18 * (n : ℝ) + 24) * ((n : ℝ) * (Nat.clog 2 n : ℝ)) +
        36 * (n : ℝ) ^ 2 + 90 * (n : ℝ) + 54 ≤ 350 * ((n : ℝ) ^ 2 * L ^ 4) := by
      have h1 : (42 * (n : ℝ)) * ((n : ℝ) * (2 * L + 1)) ≤ 126 * ((n : ℝ) ^ 2 * L ^ 4) := by
        nlinarith
      nlinarith
    have := mul_le_mul_of_nonneg_right hsub hC_nn
    linarith
  push_cast
  have hCg : 0 ≤ (C : ℝ) * ((n : ℝ) ^ 2 * L ^ 4) := mul_nonneg hC_nn hnn_g
  linarith

/-- **Theorem 3 — Worst-case time (, `main.tex:412–414`)**:
with `O(n)` static MED and `O(log⁴ n)` worst-case dynamic MED updates (`Eppstein '92`), repaired
**Algorithm 2** (`threeMinSumRadiusClient`) computes an optimal planar 3-MinSumRadius clustering
with monotone total cost `f n = O(n² log⁴ n)`. -/
theorem thm_k3_worstCase (C : ℕ) :
    ∃ f : ℕ → ℕ, Monotone f ∧
      (fun n : ℕ ↦ (f n : ℝ)) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ 2 * (Real.log n) ^ 4) ∧
      ∀ (P : Finset (Point 2)) (charge : MEBState 2 → MinSumRadiusOp 2 → ℕ),
        ChargeBoundedBy P charge (C * (P.card + 1)) (eppsteinWorstCaseCharge C P.card) C →
        (minSumRadiusSpec 2).CostHoare charge (· = (∅, ∅)) (threeMinSumRadiusClient P)
          (fun sol _ ↦ IsOptimalClustering P sol) (fun _ ↦ f P.card) := by
  refine ⟨fun n ↦ budgetThree (C * (n + 1)) (eppsteinWorstCaseCharge C n) C n, ?_,
    budgetThree_worstCase_isBigO C, fun P charge hB ↦ costHoare_threeMinSumRadius P charge hB⟩
  intro m n hmn
  exact budgetThree_mono (Nat.mul_le_mul_left C (by omega))
    (eppsteinWorstCaseCharge_mono C hmn) le_rfl hmn

/-- `Cslib.CostIsBigO` export of **Theorem 3** (expected time). -/
theorem thm_k3_costIsBigO_expected (C : ℕ) :
    Cslib.CostIsBigO atTop
      (fun n : ℕ ↦ (n : ℝ) ^ 2 * (Real.log n) ^ 2 * (Real.log (Real.log n)) ^ 2)
      (fun P : Finset (Point 2) ↦ P.card)
      (fun P ↦ budgetThree (C * (P.card + 1)) (eppsteinExpectedCharge C P.card) C P.card) := by
  refine Cslib.CostIsBigO.of_le_nat (F := fun n ↦
    budgetThree (C * (n + 1)) (eppsteinExpectedCharge C n) C n) ?_
    (budgetThree_expected_isBigO C) (fun _ ↦ le_rfl)
  intro m n hmn
  exact budgetThree_mono (Nat.mul_le_mul_left C (by omega))
    (eppsteinExpectedCharge_mono C hmn) le_rfl hmn

/-- `Cslib.CostIsBigO` export of **Theorem 3** (worst-case time). -/
theorem thm_k3_costIsBigO_worstCase (C : ℕ) :
    Cslib.CostIsBigO atTop (fun n : ℕ ↦ (n : ℝ) ^ 2 * (Real.log n) ^ 4)
      (fun P : Finset (Point 2) ↦ P.card)
      (fun P ↦ budgetThree (C * (P.card + 1)) (eppsteinWorstCaseCharge C P.card) C P.card) := by
  refine Cslib.CostIsBigO.of_le_nat (F := fun n ↦
    budgetThree (C * (n + 1)) (eppsteinWorstCaseCharge C n) C n) ?_
    (budgetThree_worstCase_isBigO C) (fun _ ↦ le_rfl)
  intro m n hmn
  exact budgetThree_mono (Nat.mul_le_mul_left C (by omega))
    (eppsteinWorstCaseCharge_mono C hmn) le_rfl hmn

end Asymptotics

end Papers.arxiv_2312_08803
