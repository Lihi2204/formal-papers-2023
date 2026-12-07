module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luogen Xu, James K. Freericks, "Efficient
   application of the factorized form of the unitary coupled-cluster ansatz for the variational
   quantum eigensolver algorithm by using linear combination of unitaries", arXiv:2302.08679,
   https://arxiv.org/abs/2302.08679, DOI: https://doi.org/10.3390/sym15071429. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_08679.LCUUCC
public import Papers.arxiv_2302_08679.PrepareGates

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# CNOT Gate Counts, Cubic Scaling, and Non-Degenerate Witness (Sections 3.1 & 3.4)

This module formalizes the CNOT gate-count derivations in Sections 3.1 and 3.4 of Luogen Xu and
James K. Freericks, *Efficient application of the factorized form of the unitary coupled-cluster
ansatz for the variational quantum eigensolver algorithm by using linear combination of unitaries*
(`arXiv:2302.08679`, `main.tex`, lines 244 and 472–478), links them
directly to the formalized `Prepare` and `Select` circuit gate lists, proves the cubic-vs-exp
crossover at rank `n ≥ 9`, and establishes an unconditional non-degenerate joint-hypothesis witness
on a 6-spin-orbital rank-2 doubles UCC factor with nontrivial intermediate JW `Z`-strings.

## Main definitions

* `Papers.arxiv_2302_08679.prepareCnotSum`: the paper's `Prepare` CNOT sum
  `2n + 2 ∑_{k=2}^{2n-1} (8k - 12)(2n + 1 - k)` (`main.tex:244`).
* `Papers.arxiv_2302_08679.prepareCnotClosedForm`: `(8 / 3)(8n^3 - 6n^2 - (41 / 4)n + 9)`.
* `Papers.arxiv_2302_08679.totalLcuCnotClosedForm`: `128n^3 - 96n^2 - 140n + 138 + 3 ρ`.

## Main results

* `Papers.arxiv_2302_08679.prepareCnotSum_eq_closedForm`: proves
  `prepareCnotSum n = prepareCnotClosedForm n` for every `n ≥ 1` (`main.tex:244`).
* `Papers.arxiv_2302_08679.totalLcuCnot_eq_closedForm`: proves
  `6 * prepareCnotSum n + 3 * (8n - 2 + ρ) = totalLcuCnotClosedForm n ρ` for every `n ≥ 1`
  (`main.tex:477`).
* `Papers.arxiv_2302_08679.totalLcuCnot_lt_exp_of_ge_nine` & `totalLcuCnot_gt_exp_eight`: proves
  exact cubic-vs-exponential crossover at `n = 9` (`main.tex:477`):
  `totalLcuCnotClosedForm n 0 < 2^(2n - 1)` for all `n ≥ 9`, whereas at `n = 8` it exceeds `2^15`.
* `Papers.arxiv_2302_08679.prepareCircuit_arity_gate_counts`,
  `selectRankNCircuit_gate_counts`, and `selectRankNCircuitGen_gate_counts`: proves exact gate
  counts directly on `hierarchicalPrepareCircuit`, `selectRankNCircuit`, and
  `selectRankNCircuitGen`.
* `Papers.arxiv_2302_08679.ucc_lcu_nondegenerate_witness` and `ucc_lcu_nonHF_witness`:
  unconditional non-degenerate witnesses instantiating `FermionicCAR`, nontrivial JW `Z`-strings,
  `1 < s_Pauli < 2`, `uccGenerator ≠ 0`, `ucc_lcu_blockEncoding` / `*_of_disjoint`, 1-step padded
  OAA, 4-step `OAA^4` all-angles composition, and rank-2 CNOT counts on `N = 6` (both
  Hartree–Fock ordered and arbitrary interleaved orbitals).
-/

public section

namespace Papers.arxiv_2302_08679

open Matrix Cslib.Quantum
open PaperLib.QuantumInformation (piKronecker_apply)
open scoped Kronecker

/-! ### 1. Exact algebraic CNOT formulas (`main.tex:244, 477`) -/

/-- The paper's `Prepare` CNOT summation `2n + 2 ∑_{k=2}^{2n-1} (8k - 12)(2n + 1 - k)`
(`main.tex:244`). -/
def prepareCnotSum (n : ℕ) : ℚ :=
  2 * (n : ℚ) +
    2 * ∑ k ∈ Finset.Icc 2 (2 * n - 1), (8 * (k : ℚ) - 12) * (2 * (n : ℚ) + 1 - (k : ℚ))

/-- Closed-form cubic `Prepare` CNOT count `(8 / 3)(8n^3 - 6n^2 - (41 / 4)n + 9)`
(`main.tex:244`). -/
def prepareCnotClosedForm (n : ℕ) : ℚ :=
  (8 / 3 : ℚ) * (8 * (n : ℚ) ^ 3 - 6 * (n : ℚ) ^ 2 - (41 / 4 : ℚ) * (n : ℚ) + 9)

/-- Closed-form total LCU-OAA CNOT count `128n^3 - 96n^2 - 140n + 138 + 3ρ` (`main.tex:477`). -/
def totalLcuCnotClosedForm (n : ℕ) (rhoSum : ℚ) : ℚ :=
  128 * (n : ℚ) ^ 3 - 96 * (n : ℚ) ^ 2 - 140 * (n : ℚ) + 138 + 3 * rhoSum

private theorem sum_8k_sub_12 (m : ℕ) (hm : 1 ≤ m) :
    ∑ k ∈ Finset.Icc 2 (2 * m - 1), (8 * (k : ℚ) - 12) =
      16 * (m : ℚ) ^ 2 - 32 * (m : ℚ) + 16 := by
  induction m with
  | zero => omega
  | succ r ihr =>
    by_cases hr : r = 0
    · subst hr; simp; norm_num
    · have hsp : Finset.Icc 2 (2 * (r + 1) - 1) =
          insert (2 * r + 1) (insert (2 * r) (Finset.Icc 2 (2 * r - 1))) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hn1 : 2 * r + 1 ∉ insert (2 * r) (Finset.Icc 2 (2 * r - 1)) := by
        simp only [Finset.mem_insert, Finset.mem_Icc]; omega
      have hn2 : 2 * r ∉ Finset.Icc 2 (2 * r - 1) := by
        simp only [Finset.mem_Icc]; omega
      rw [hsp, Finset.sum_insert hn1, Finset.sum_insert hn2, ihr (Nat.pos_of_ne_zero hr)]
      push_cast; ring

/-- **Exact `Prepare` CNOT identity** (`main.tex:244`): for every rank `n ≥ 1`,
`2n + 2 ∑_{k=2}^{2n-1} (8k - 12)(2n + 1 - k) = (8 / 3)(8n^3 - 6n^2 - (41 / 4)n + 9)`. -/
theorem prepareCnotSum_eq_closedForm {n : ℕ} (hn : 1 ≤ n) :
    prepareCnotSum n = prepareCnotClosedForm n := by
  induction n with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm
      simp [prepareCnotSum, prepareCnotClosedForm]
      norm_num
    · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm
      have hih := ih hm1
      unfold prepareCnotSum prepareCnotClosedForm at hih ⊢
      have hsplit : Finset.Icc 2 (2 * (m + 1) - 1) =
          insert (2 * m + 1) (insert (2 * m) (Finset.Icc 2 (2 * m - 1))) := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnm1 : 2 * m + 1 ∉ insert (2 * m) (Finset.Icc 2 (2 * m - 1)) := by
        simp only [Finset.mem_insert, Finset.mem_Icc]; omega
      have hnm2 : 2 * m ∉ Finset.Icc 2 (2 * m - 1) := by
        simp only [Finset.mem_Icc]; omega
      rw [hsplit, Finset.sum_insert hnm1, Finset.sum_insert hnm2]
      have hshift :
          (∑ k ∈ Finset.Icc 2 (2 * m - 1),
            (8 * (k : ℚ) - 12) * (2 * ((m + 1 : ℕ) : ℚ) + 1 - (k : ℚ))) =
          (∑ k ∈ Finset.Icc 2 (2 * m - 1),
            (8 * (k : ℚ) - 12) * (2 * (m : ℚ) + 1 - (k : ℚ))) +
          2 * ∑ k ∈ Finset.Icc 2 (2 * m - 1), (8 * (k : ℚ) - 12) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        push_cast; ring
      rw [hshift, sum_8k_sub_12 m hm1]
      push_cast at hih ⊢
      linear_combination hih

/-- **Exact total LCU-OAA CNOT identity** (`main.tex:477`): combining 6 calls to `Prepare`
(`W`, `W†`, `W`, each using `Prepare` and `Prepare†`) with 3 calls to `Select(U)` of cost
`8n - 2 + ρ` yields `128n^3 - 96n^2 - 140n + 138 + 3ρ` for every rank `n ≥ 1`. -/
theorem totalLcuCnot_eq_closedForm {n : ℕ} (hn : 1 ≤ n) (rhoSum : ℚ) :
    6 * prepareCnotSum n + 3 * (8 * (n : ℚ) - 2 + rhoSum) =
      totalLcuCnotClosedForm n rhoSum := by
  rw [prepareCnotSum_eq_closedForm hn]
  unfold prepareCnotClosedForm totalLcuCnotClosedForm
  ring

/-! ### 2. Cubic-vs-exponential scaling crossover at rank `n = 9` (`main.tex:477`) -/

/-- Exact natural-number cubic CNOT count `128n^3 - 96n^2 - 140n + 138` (always nonnegative for
`n ≥ 1`). -/
def totalLcuCnotNat (n : ℕ) : ℕ :=
  128 * n ^ 3 + 138 - (96 * n ^ 2 + 140 * n)

theorem totalLcuCnotNat_cast_eq {n : ℕ} (hn : 1 ≤ n) :
    (totalLcuCnotNat n : ℚ) = totalLcuCnotClosedForm n 0 := by
  have hle : 96 * n ^ 2 + 140 * n ≤ 128 * n ^ 3 + 138 := by
    by_cases h1 : n = 1
    · subst h1; decide
    · have h2 : 2 ≤ n := by omega
      nlinarith [sq_nonneg (n - 2)]
  unfold totalLcuCnotNat totalLcuCnotClosedForm
  rw [Nat.cast_sub hle]
  push_cast; ring

/-- **Cubic-vs-exponential crossover at `n ≥ 9`** (`main.tex:477`): for every rank `n ≥ 9`, the
cubic LCU-OAA CNOT count `128n^3 - 96n^2 - 140n + 138` is strictly smaller than `2^(2n - 1)` (the
exponential base scaling of CNOT-cascade / FEB methods). -/
theorem totalLcuCnot_lt_exp_of_ge_nine {n : ℕ} (hn : 9 ≤ n) :
    totalLcuCnotClosedForm n 0 < (2 : ℚ) ^ (2 * n - 1) := by
  rw [← totalLcuCnotNat_cast_eq (by omega)]
  have hnat : totalLcuCnotNat n < 2 ^ (2 * n - 1) := by
    have haux : ∀ k : ℕ, totalLcuCnotNat (9 + k) < 2 ^ (2 * (9 + k) - 1) := by
      intro k
      induction k with
      | zero => decide
      | succ k ih =>
        set m := 9 + k
        have hm : 9 ≤ m := by omega
        have hstep_exp : 2 ^ (2 * (m + 1) - 1) = 4 * 2 ^ (2 * m - 1) := by
          have hexp : 2 * (m + 1) - 1 = (2 * m - 1) + 2 := by omega
          rw [hexp, pow_add]; ring
        have hle_m : 96 * m ^ 2 + 140 * m ≤ 128 * m ^ 3 + 138 := by nlinarith
        have hle_m1 : 96 * (m + 1) ^ 2 + 140 * (m + 1) ≤ 128 * (m + 1) ^ 3 + 138 := by nlinarith
        have hpoly : totalLcuCnotNat (m + 1) ≤ 4 * totalLcuCnotNat m := by
          unfold totalLcuCnotNat
          zify [hle_m, hle_m1]
          nlinarith
        have h9 : 9 + (k + 1) = m + 1 := by omega
        rw [h9, hstep_exp]
        omega
    have heq : n = 9 + (n - 9) := by omega
    rw [heq]
    exact haux (n - 9)
  exact_mod_cast hnat

/-- Sharpness of the `n ≥ 9` threshold: at `n = 8`, `totalLcuCnotClosedForm 8 0 = 58410 > 32768 =
2^(2 * 8 - 1)`. -/
theorem totalLcuCnot_gt_exp_eight :
    (2 : ℚ) ^ (2 * 8 - 1) < totalLcuCnotClosedForm 8 0 := by
  unfold totalLcuCnotClosedForm
  norm_num

/-! ### 3. Direct gate counts on the formalized `Prepare` and `Select` circuits -/

/-- Exact number of gates of arity `a` in a quantum circuit `C`. -/
def countGatesOfArity {m : ℕ} (C : Circuit m) (a : ℕ) : ℕ :=
  (C.filter fun g ↦ decide (g.arity = a)).length

/-- **Direct `Prepare` circuit gate-arity profile**: in `hierarchicalPrepareCircuit (2 * n)` (for
both the paper's `paperPrepareCircuit` and the repaired `lcuPrepareCircuitL`/`R`), there is 1
single-qubit gate (arity `1`) and, for every control count `1 ≤ k ≤ 2 * n - 1`, EXACTLY
`2 * n + 1 - k` gates of arity `k + 1` (`k` controls: `2 * n - k` multi-controlled Hadamards plus
1 multi-controlled `R_Y`), directly matching the multiplicity `(2n + 1 - k)` in `main.tex:244`. -/
theorem prepareCircuit_arity_gate_counts {n : ℕ} (hn : 1 ≤ n) (rxInit : Bool)
    (θ₁ : ℝ) (θs : Fin (2 * n - 1) → ℝ) :
    countGatesOfArity (hierarchicalPrepareCircuit (2 * n) (by omega) rxInit θ₁ θs) 1 = 1 ∧
    ∀ k : ℕ, 1 ≤ k → k ≤ 2 * n - 1 →
      countGatesOfArity (hierarchicalPrepareCircuit (2 * n) (by omega) rxInit θ₁ θs) (k + 1) =
        2 * n + 1 - k := by
  have hmod_count (r : ℕ) (hr : r + 1 < 2 * n) (θ : ℝ) (a : ℕ) :
      countGatesOfArity (prepareModule (2 * n) r hr θ) a =
        if a = r + 2 then 2 * n - r else 0 := by
    unfold countGatesOfArity
    rw [prepareModule_eq_append, List.filter_append, List.length_append]
    have hH : ((ctrlHadamardLayer (2 * n) (r + 1) (by omega) (fun i ↦ decide (i.val = r))).filter
        fun g ↦ decide (g.arity = a)).length = if a = r + 2 then 2 * n - (r + 1) else 0 := by
      rw [ctrlHadamardLayer_eq_ofFn]
      by_cases ha : a = r + 2
      · subst ha
        rw [ite_eq_left rfl, List.filter_eq_self.mpr (by
          intro g hg; rw [List.mem_ofFn] at hg; obtain ⟨i, rfl⟩ := hg; simp), List.length_ofFn]
      · rw [ite_eq_right ha, List.filter_eq_nil_iff.mpr (by
          intro g hg; rw [List.mem_ofFn] at hg; obtain ⟨i, rfl⟩ := hg
          simp [show r + 1 + 1 ≠ a by omega]), List.length_nil]
    by_cases ha : a = r + 2
    · subst ha
      rw [hH]
      simp only [↓reduceIte, List.filter_cons, List.filter_nil, decide_true, List.length_cons,
        List.length_nil]
      omega
    · rw [hH]
      have hne : r + 2 ≠ a := Ne.symm ha
      simp [ha, hne]
  have hpref : ∀ (r : ℕ) (hr : r ≤ 2 * n - 1) (a : ℕ),
      countGatesOfArity (hierarchicalPreparePrefix (2 * n) (by omega) rxInit θ₁ θs r hr) a =
        if a = 1 then 1
        else if 2 ≤ a ∧ a ≤ r + 1 then 2 * n + 2 - a
        else 0 := by
    intro r
    induction r with
    | zero =>
      intro _ a
      unfold countGatesOfArity
      rw [hierarchicalPreparePrefix_zero]
      by_cases ha1 : a = 1
      · subst ha1; simp
      · have hne : 1 ≠ a := Ne.symm ha1
        have hnot : ¬(2 ≤ a ∧ a ≤ 0 + 1) := by omega
        simp [ha1, hne, hnot]
    | succ r ih =>
      intro hr a
      unfold countGatesOfArity
      rw [hierarchicalPreparePrefix_succ, List.filter_append, List.length_append]
      change countGatesOfArity _ a + countGatesOfArity _ a = _
      rw [ih (by omega) a, hmod_count r (by omega)]
      by_cases ha1 : a = 1
      · subst ha1; simp
      · by_cases ha_top : a = r + 2
        · subst ha_top
          have hnot : ¬(2 ≤ r + 2 ∧ r + 2 ≤ r + 1) := by omega
          have hyes : 2 ≤ r + 2 ∧ r + 2 ≤ r + 1 + 1 := by omega
          rw [ite_eq_right ha1, ite_eq_right ha1, ite_eq_right hnot, ite_eq_left rfl,
            ite_eq_left hyes, zero_add]
          omega
        · have hiff : (2 ≤ a ∧ a ≤ r + 1 + 1) ↔ (2 ≤ a ∧ a ≤ r + 1) := by omega
          simp only [ha1, ha_top, hiff, ↓reduceIte, add_zero]
  have hfull := hpref (2 * n - 1) le_rfl
  constructor
  · simpa [hierarchicalPrepareCircuit_eq_prefix] using hfull 1
  · intro k hk1 hk2
    have h := hfull (k + 1)
    have hne1 : k + 1 ≠ 1 := by omega
    have hmem : 2 ≤ k + 1 ∧ k + 1 ≤ 2 * n - 1 + 1 := by omega
    rw [hierarchicalPrepareCircuit_eq_prefix, h, ite_eq_right hne1, ite_eq_left hmem]
    omega

/-- **Direct `Select(U)` circuit gate count**: in `selectRankNCircuit hn active`:
* `selectRankNSteps active` uses EXACTLY `4 * n - 2` two-qubit CZ gates (`2n - 1` adjacent-pair
  steps, matching `main.tex:477`);
* `selectRankNCircuit hn active` uses EXACTLY `6 * n - 2 + jwCount` two-qubit controlled gates
  (saving `2n` CNOTs relative to the paper's `8n - 2 + ∑ ρ_i` by eliminating anti-controlled `IZ`
  initialization) plus at most 2 single-qubit ancilla `Z` gates (`0` extra CNOTs). -/
theorem selectRankNCircuit_gate_counts {N n : ℕ} (hn : 1 ≤ n)
    (active : Fin (2 * n) → Fin N) :
    let jwCount := ((List.finRange N).filter fun m ↦
      decide (∀ t : Fin (2 * n), active t ≠ m) && jwZStringMask active m).length
    countGatesOfArity (selectRankNSteps active) 2 = 4 * n - 2 ∧
    countGatesOfArity (selectRankNCircuit hn active) 2 = 6 * n - 2 + jwCount ∧
    countGatesOfArity (selectRankNCircuit hn active) 1 ≤ 2 := by
  intro jwCount
  have hsteps_arity : countGatesOfArity (selectRankNSteps active) 2 = 4 * n - 2 ∧
      countGatesOfArity (selectRankNSteps active) 1 = 0 := by
    have haux (a : ℕ) : countGatesOfArity (selectRankNSteps active) a =
        if a = 2 then 4 * n - 2 else 0 := by
      unfold countGatesOfArity
      rw [selectRankNSteps_eq_flatten]
      have hlen : ∀ (d : ℕ) (hd : d ≤ 2 * n - 1),
          (((List.ofFn fun m : Fin d ↦
            [placeCtrlAncSys (M := 2 * n) ⟨m.val + 1, by omega⟩ true (active ⟨m.val, by omega⟩)
               Gate.pauliZ,
             placeCtrlAncSys (M := 2 * n) ⟨m.val + 1, by omega⟩ true (active ⟨m.val + 1, by omega⟩)
               Gate.pauliZ]).flatten).filter fun g ↦ decide (g.arity = a)).length =
          if a = 2 then 2 * d else 0 := by
        intro d
        induction d with
        | zero => intro _; simp
        | succ d ih =>
          intro hd
          have hsp : (List.ofFn fun m : Fin (d + 1) ↦
              [placeCtrlAncSys (M := 2 * n) ⟨m.val + 1, by omega⟩ true (active ⟨m.val, by omega⟩)
                 Gate.pauliZ,
               placeCtrlAncSys (M := 2 * n) ⟨m.val + 1, by omega⟩ true
                 (active ⟨m.val + 1, by omega⟩) Gate.pauliZ]).flatten =
              (List.ofFn fun m : Fin d ↦
                [placeCtrlAncSys (M := 2 * n) ⟨m.val + 1, by omega⟩ true (active ⟨m.val, by omega⟩)
                   Gate.pauliZ,
                 placeCtrlAncSys (M := 2 * n) ⟨m.val + 1, by omega⟩ true
                   (active ⟨m.val + 1, by omega⟩) Gate.pauliZ]).flatten ++
              [placeCtrlAncSys (M := 2 * n) ⟨d + 1, by omega⟩ true (active ⟨d, by omega⟩)
                 Gate.pauliZ,
               placeCtrlAncSys (M := 2 * n) ⟨d + 1, by omega⟩ true (active ⟨d + 1, by omega⟩)
                 Gate.pauliZ] := by
            rw [List.ofFn_succ', List.concat_eq_append, List.flatten_append, List.flatten_cons,
              List.flatten_nil, List.append_nil]; rfl
          rw [hsp, List.filter_append, List.length_append, ih (by omega)]
          by_cases ha : a = 2
          · subst ha
            simp only [↓reduceIte, List.filter_cons, List.filter_nil, placeCtrlAncSys_arity,
              decide_true, List.length_cons, List.length_nil]
            omega
          · have hne : 2 ≠ a := Ne.symm ha
            simp [ha, hne, placeCtrlAncSys_arity]
      have h := hlen (2 * n - 1) le_rfl
      rw [h]
      split_ifs <;> omega
    exact ⟨by simpa using haux 2, by simpa using haux 1⟩
  have hmap_ctrl (a₀ : Fin (2 * n)) (cb : Bool) (U : Gate 1) (ls : List (Fin N)) (a : ℕ) :
      countGatesOfArity (ls.map fun m ↦ placeCtrlAncSys a₀ cb m U) a =
        if a = 2 then ls.length else 0 := by
    unfold countGatesOfArity
    induction ls with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons, List.filter_cons, placeCtrlAncSys_arity]
      by_cases ha : a = 2
      · subst ha; simp [ih]
      · have hne : 2 ≠ a := Ne.symm ha
        simp [ha, hne, ih]
  have hinit2 : countGatesOfArity (selectRankNInit hn active) 2 = 2 * n + jwCount := by
    unfold countGatesOfArity
    rw [selectRankNInit_eq_append]
    simp only [List.filter_append, List.length_append]
    change countGatesOfArity _ 2 + countGatesOfArity _ 2 + countGatesOfArity _ 2 +
      countGatesOfArity _ 2 = _
    have hph : countGatesOfArity (if Odd (n * (n - 1) / 2) then
        [placeAncZ (M := 2 * n) (N := N) ⟨0, by omega⟩] else []) 2 = 0 := by
      split_ifs <;> simp [countGatesOfArity, placeAncZ_arity]
    have hy : countGatesOfArity
        [placeCtrlAncSys (M := 2 * n) ⟨0, by omega⟩ true (active ⟨0, by omega⟩) gatePauliY] 2 =
        1 := by
      simp [countGatesOfArity, placeCtrlAncSys_arity]
    rw [hph, hmap_ctrl, hy, hmap_ctrl]
    simp only [↓reduceIte, List.length_ofFn]
    dsimp only [jwCount]
    omega
  have hinit1 : countGatesOfArity (selectRankNInit hn active) 1 ≤ 1 := by
    unfold countGatesOfArity
    rw [selectRankNInit_eq_append]
    simp only [List.filter_append, List.length_append]
    change countGatesOfArity _ 1 + countGatesOfArity _ 1 + countGatesOfArity _ 1 +
      countGatesOfArity _ 1 ≤ 1
    have hph : countGatesOfArity (if Odd (n * (n - 1) / 2) then
        [placeAncZ (M := 2 * n) (N := N) ⟨0, by omega⟩] else []) 1 ≤ 1 := by
      split_ifs <;> simp [countGatesOfArity, placeAncZ_arity]
    have hy : countGatesOfArity
        [placeCtrlAncSys (M := 2 * n) ⟨0, by omega⟩ true (active ⟨0, by omega⟩) gatePauliY] 1 =
        0 := by
      simp [countGatesOfArity, placeCtrlAncSys_arity]
    rw [hmap_ctrl, hy, hmap_ctrl]
    simp only [OfNat.one_ne_ofNat, ↓reduceIte, add_zero]
    exact hph
  refine ⟨hsteps_arity.1, ?_, ?_⟩
  · unfold countGatesOfArity
    rw [selectRankNCircuit_eq_append]
    simp only [List.filter_append, List.length_append]
    change countGatesOfArity _ 2 + countGatesOfArity _ 2 + countGatesOfArity _ 2 = _
    have hbr : countGatesOfArity [placeAncZ (M := 2 * n) (N := N) ⟨n, by omega⟩] 2 = 0 := by
      simp [countGatesOfArity, placeAncZ_arity]
    rw [hinit2, hsteps_arity.1, hbr]
    omega
  · unfold countGatesOfArity
    rw [selectRankNCircuit_eq_append]
    simp only [List.filter_append, List.length_append]
    change countGatesOfArity _ 1 + countGatesOfArity _ 1 + countGatesOfArity _ 1 ≤ 2
    have hbr : countGatesOfArity [placeAncZ (M := 2 * n) (N := N) ⟨n, by omega⟩] 1 = 1 := by
      simp [countGatesOfArity, placeAncZ_arity]
    rw [hsteps_arity.2, hbr]
    omega

/-! ### 4. Unconditional non-degenerate joint-hypothesis witness (`N = 6`, rank 2) -/

/-- **Unconditional non-degenerate joint-hypothesis witness**: instantiates the full end-to-end
LCU-UCC pipeline on `N = 6` spin-orbitals, rank `n = 2`, active orbitals `active = ![0, 2, 3, 5]`
(with nontrivial intermediate Jordan–Wigner `Z`-strings on inactive sites `1` and `4`), angle
`θ = π / 6`, and Hartree–Fock reference state `|101000⟩`, jointly witnessing:
1. Strict monotonicity of `active` and nontrivial intermediate JW `Z`-sites (`1` and `4`);
2. Nonzero UCC generator `A - A† ≠ 0` on `jwCAR 6`;
3. Strict subnormalization window `1 < s_Pauli(2, π/6) < 2`;
4. Exact unitary LCU block encoding (`ucc_lcu_blockEncoding`) on `4 + 6 = 10` qubits;
5. Exact 1-step padded OAA application (`ucc_lcu_oaa_exact_small_angle`) on `|101000⟩`;
6. Exact rank-2 CNOT counts `prepareCnotSum 2 = 76` and `totalLcuCnotClosedForm 2 2 = 504`. -/
theorem ucc_lcu_nondegenerate_witness :
    let active : Fin (2 * 2) → Fin 6 := ![0, 2, 3, 5]
    let θ : ℝ := Real.pi / 6
    let ψ : (Fin 6 → Bool) → ℂ := (ket ![true, false, true, false, false, false]).ofLp
    let U := NormedSpace.exp ((θ : ℂ) •
      (jwCAR 6).uccGenerator (occOfActive active) (virOfActive active))
    let s := uccPauliL1Norm 2 (by decide) θ
    let W := lcuWalk (lcuPrepareCircuitL 2 (by decide) θ).matrix.1
      (lcuPrepareCircuitR 2 (by decide) θ).matrix.1
      (rankNSelectUnitary (by decide) active)
    let e : (Bool × (Fin (2 * 2) → Bool)) × (Fin 6 → Bool) ≃
      Bool × ((Fin (2 * 2) → Bool) × (Fin 6 → Bool)) :=
      Equiv.prodAssoc Bool (Fin (2 * 2) → Bool) (Fin 6 → Bool)
    let Wpad := (paddingRotation s ⊗ₖ W).submatrix e e
    let Rpad := lcuReflect (β := Fin 6 → Bool) (false, fun _ : Fin (2 * 2) ↦ false)
    let ket0 : (Bool × (Fin (2 * 2) → Bool)) → ℂ :=
      (ket (false, fun _ : Fin (2 * 2) ↦ false)).ofLp
    StrictMono active ∧
    jwZStringMask active 1 = true ∧
    jwZStringMask active 4 = true ∧
    (jwCAR 6).uccGenerator (occOfActive active) (virOfActive active) ≠ 0 ∧
    (1 < s ∧ s < 2) ∧
    (-(Wpad * Rpad * Wpadᴴ * Rpad * Wpad)) *ᵥ kronVec ket0 ψ = kronVec ket0 (U *ᵥ ψ) ∧
    prepareCnotSum 2 = 76 ∧
    totalLcuCnotClosedForm 2 2 = 504 := by
  intro active θ ψ U s W e Wpad Rpad ket0
  have hact : StrictMono active := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [active]
  have hjw1 : jwZStringMask active 1 = true := by
    rw [jwZStringMask_eq_decide]
    have hcard : (Finset.univ.filter fun t : Fin (2 * 2) ↦ active t < (1 : Fin 6)).card = 1 := by
      decide
    rw [hcard]; decide
  have hjw4 : jwZStringMask active 4 = true := by
    rw [jwZStringMask_eq_decide]
    have hcard : (Finset.univ.filter fun t : Fin (2 * 2) ↦ active t < (4 : Fin 6)).card = 3 := by
      decide
    rw [hcard]; decide
  have hgen_ne : (jwCAR 6).uccGenerator (occOfActive active) (virOfActive active) ≠ 0 := by
    intro h0
    have hsq := (jwCAR 6).uccGenerator_sq (by decide) (occOfActive_injective hact)
      (virOfActive_injective hact) (occOfActive_ne_virOfActive hact)
    rw [h0, zero_pow (by decide)] at hsq
    have hp := jwRankN_projector_eq_sum (by decide) active hact
    have hP0 : (jwCAR 6).uccProjector (occOfActive active) (virOfActive active) = 0 := by
      have := congrArg Neg.neg hsq; simpa using this.symm
    rw [hP0] at hp
    have hdiag := congrFun (congrFun hp ![true, false, true, false, false, false])
      ![true, false, true, false, false, false]
    have hterm (zBits : Fin (2 * 2) → Bool)
        (_ : zBits ∈ Finset.univ.filter fun b : Fin (2 * 2) → Bool ↦ Even (boolWeight b)) :
        rankNIZSign zBits * pauliStringMat (rankNIZString active zBits)
          ![true, false, true, false, false, false] ![true, false, true, false, false, false] =
        1 := by
      rw [rankNIZSign_eq_pow, pauliStringMat_eq_piKronecker, piKronecker_apply, Fin.prod_univ_six]
      have ha0 := rankNIZString_apply_active hact zBits 0
      have ha1 := rankNIZString_apply_active hact zBits 1
      have ha2 := rankNIZString_apply_active hact zBits 2
      have ha3 := rankNIZString_apply_active hact zBits 3
      have hi1 : rankNIZString active zBits 1 = .I :=
        rankNIZString_apply_inactive zBits (fun t => by fin_cases t <;> decide)
      have hi4 : rankNIZString active zBits 4 = .I :=
        rankNIZString_apply_inactive zBits (fun t => by fin_cases t <;> decide)
      change ((-1 : ℂ) ^ boolWeight (fun r : Fin 2 ↦ zBits ⟨r.val, by omega⟩)) *
          (pauliLetterMat (rankNIZString active zBits (active 0)) true true *
           pauliLetterMat (rankNIZString active zBits 1) false false *
           pauliLetterMat (rankNIZString active zBits (active 1)) true true *
           pauliLetterMat (rankNIZString active zBits (active 2)) false false *
           pauliLetterMat (rankNIZString active zBits 4) false false *
           pauliLetterMat (rankNIZString active zBits (active 3)) false false) = 1
      rw [ha0, ha1, ha2, ha3, hi1, hi4]
      have hw : boolWeight (fun r : Fin 2 ↦ zBits ⟨r.val, by omega⟩) =
          (if zBits 0 = true then 1 else 0) + (if zBits 1 = true then 1 else 0) := by
        rw [boolWeight_eq, Finset.card_filter, Fin.sum_univ_two]; rfl
      rw [hw]
      cases zBits 0 <;> cases zBits 1 <;> cases zBits 2 <;> cases zBits 3 <;> simp
    simp only [Matrix.zero_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul] at hdiag
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one] at hdiag
    have hpos : 0 < (Finset.univ.filter fun b : Fin (2 * 2) → Bool ↦ Even (boolWeight b)).card :=
      Finset.card_pos.mpr ⟨fun _ ↦ false,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [boolWeight_eq]⟩⟩
    exact absurd hdiag.symm (mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr hpos.ne'))
  have hθ_abs : |θ| ≤ Real.pi / 4 := by
    rw [abs_of_pos (by positivity : (0 : ℝ) < θ)]
    dsimp only [θ]; linarith [Real.pi_pos]
  have hs_win : 1 < s ∧ s < 2 := by
    have hse := uccPauliL1Norm_eq 2 (by decide) θ
    have hsin : Real.sin θ = 1 / 2 := Real.sin_pi_div_six
    have hcos : Real.cos θ = Real.sqrt 3 / 2 := Real.cos_pi_div_six
    have hsq3_lo : (17 / 10 : ℝ) < Real.sqrt 3 := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hsq3_hi : Real.sqrt 3 < (18 / 10 : ℝ) := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    change 1 < uccPauliL1Norm 2 (by decide) θ ∧ uccPauliL1Norm 2 (by decide) θ < 2
    rw [hse, hsin, hcos, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    norm_num at *
    constructor <;> linarith
  have hoaa := ucc_lcu_oaa_exact_small_angle (by decide) active hact hθ_abs ψ
  have hprep76 : prepareCnotSum 2 = 76 := by
    rw [prepareCnotSum_eq_closedForm (by decide)]
    unfold prepareCnotClosedForm; norm_num
  have htot504 : totalLcuCnotClosedForm 2 2 = 504 := by
    unfold totalLcuCnotClosedForm; norm_num
  exact ⟨hact, hjw1, hjw4, hgen_ne, hs_win, hoaa, hprep76, htot504⟩

/-- **Direct generalized `Select(U)` circuit gate count**: for arbitrary occupied mask `isOcc` and
phase bit `phaseNeg`, `selectRankNCircuitGen hn active isOcc phaseNeg` uses the EXACT SAME
`6 * n - 2 + jwCount` two-qubit controlled gates as `selectRankNCircuit` (`0` extra CNOTs!),
together with at most `2 * n` single-qubit ancilla `Z` gates. -/
theorem selectRankNCircuitGen_gate_counts {N n : ℕ} (hn : 1 ≤ n)
    (active : Fin (2 * n) → Fin N) (isOcc : Fin (2 * n) → Bool) (phaseNeg : Bool) :
    let jwCount := ((List.finRange N).filter fun m ↦
      decide (∀ t : Fin (2 * n), active t ≠ m) && jwZStringMask active m).length
    countGatesOfArity (selectRankNSteps active) 2 = 4 * n - 2 ∧
    countGatesOfArity (selectRankNCircuitGen hn active isOcc phaseNeg) 2 =
      6 * n - 2 + jwCount ∧
    countGatesOfArity (selectRankNCircuitGen hn active isOcc phaseNeg) 1 ≤ 2 * n := by
  intro jwCount
  have hsteps_arity : countGatesOfArity (selectRankNSteps active) 2 = 4 * n - 2 ∧
      countGatesOfArity (selectRankNSteps active) 1 = 0 := by
    have h0 := selectRankNCircuit_gate_counts hn active
    refine ⟨h0.1, ?_⟩
    unfold countGatesOfArity
    rw [selectRankNSteps_eq_flatten]
    have hlen : ∀ (d : ℕ) (hd : d ≤ 2 * n - 1),
        (((List.ofFn fun m : Fin d ↦
          [placeCtrlAncSys (M := 2 * n) ⟨m.val + 1, by omega⟩ true (active ⟨m.val, by omega⟩)
             Gate.pauliZ,
           placeCtrlAncSys (M := 2 * n) ⟨m.val + 1, by omega⟩ true (active ⟨m.val + 1, by omega⟩)
             Gate.pauliZ]).flatten).filter fun g ↦ decide (g.arity = 1)).length = 0 := by
      intro d
      induction d with
      | zero => intro _; simp
      | succ d ih =>
        intro hd
        have hsp : (List.ofFn fun m : Fin (d + 1) ↦
            [placeCtrlAncSys (M := 2 * n) ⟨m.val + 1, by omega⟩ true (active ⟨m.val, by omega⟩)
               Gate.pauliZ,
             placeCtrlAncSys (M := 2 * n) ⟨m.val + 1, by omega⟩ true
               (active ⟨m.val + 1, by omega⟩) Gate.pauliZ]).flatten =
            (List.ofFn fun m : Fin d ↦
              [placeCtrlAncSys (M := 2 * n) ⟨m.val + 1, by omega⟩ true (active ⟨m.val, by omega⟩)
                 Gate.pauliZ,
               placeCtrlAncSys (M := 2 * n) ⟨m.val + 1, by omega⟩ true
                 (active ⟨m.val + 1, by omega⟩) Gate.pauliZ]).flatten ++
            [placeCtrlAncSys (M := 2 * n) ⟨d + 1, by omega⟩ true (active ⟨d, by omega⟩)
               Gate.pauliZ,
             placeCtrlAncSys (M := 2 * n) ⟨d + 1, by omega⟩ true (active ⟨d + 1, by omega⟩)
               Gate.pauliZ] := by
          rw [List.ofFn_succ', List.concat_eq_append, List.flatten_append, List.flatten_cons,
            List.flatten_nil, List.append_nil]; rfl
        rw [hsp, List.filter_append, List.length_append, ih (by omega)]
        simp [placeCtrlAncSys_arity]
    exact hlen (2 * n - 1) le_rfl
  have hmap_ctrl (a₀ : Fin (2 * n)) (cb : Bool) (U : Gate 1) (ls : List (Fin N)) (a : ℕ) :
      countGatesOfArity (ls.map fun m ↦ placeCtrlAncSys a₀ cb m U) a =
        if a = 2 then ls.length else 0 := by
    unfold countGatesOfArity
    induction ls with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons, List.filter_cons, placeCtrlAncSys_arity]
      by_cases ha : a = 2
      · subst ha; simp [ih]
      · have hne : 2 ≠ a := Ne.symm ha
        simp [ha, hne, ih]
  have hinit2 : countGatesOfArity
      (selectRankNInitGen hn active (phaseNeg ^^ !isOcc ⟨0, by omega⟩)) 2 = 2 * n + jwCount := by
    unfold countGatesOfArity
    rw [selectRankNInitGen_eq_append]
    simp only [List.filter_append, List.length_append]
    change countGatesOfArity _ 2 + countGatesOfArity _ 2 + countGatesOfArity _ 2 +
      countGatesOfArity _ 2 = _
    have hph : countGatesOfArity
        (if (phaseNeg ^^ !isOcc ⟨0, by omega⟩) then
          [placeAncZ (M := 2 * n) (N := N) ⟨0, by omega⟩] else []) 2 = 0 := by
      split_ifs <;> simp [countGatesOfArity, placeAncZ_arity]
    have hy : countGatesOfArity
        [placeCtrlAncSys (M := 2 * n) ⟨0, by omega⟩ true (active ⟨0, by omega⟩) gatePauliY] 2 =
        1 := by
      simp [countGatesOfArity, placeCtrlAncSys_arity]
    rw [hph, hmap_ctrl, hy, hmap_ctrl]
    simp only [↓reduceIte, List.length_ofFn]
    dsimp only [jwCount]
    omega
  have hinit1 : countGatesOfArity
      (selectRankNInitGen hn active (phaseNeg ^^ !isOcc ⟨0, by omega⟩)) 1 ≤ 1 := by
    unfold countGatesOfArity
    rw [selectRankNInitGen_eq_append]
    simp only [List.filter_append, List.length_append]
    change countGatesOfArity _ 1 + countGatesOfArity _ 1 + countGatesOfArity _ 1 +
      countGatesOfArity _ 1 ≤ 1
    have hph : countGatesOfArity
        (if (phaseNeg ^^ !isOcc ⟨0, by omega⟩) then
          [placeAncZ (M := 2 * n) (N := N) ⟨0, by omega⟩] else []) 1 ≤ 1 := by
      split_ifs <;> simp [countGatesOfArity, placeAncZ_arity]
    have hy : countGatesOfArity
        [placeCtrlAncSys (M := 2 * n) ⟨0, by omega⟩ true (active ⟨0, by omega⟩) gatePauliY] 1 =
        0 := by
      simp [countGatesOfArity, placeCtrlAncSys_arity]
    rw [hmap_ctrl, hy, hmap_ctrl]
    simp only [OfNat.one_ne_ofNat, ↓reduceIte, add_zero]
    exact hph
  have hparZ : countGatesOfArity (selectRankNParityZ (N := N) hn isOcc) 2 = 0 ∧
      countGatesOfArity (selectRankNParityZ (N := N) hn isOcc) 1 ≤ 2 * n - 1 := by
    unfold countGatesOfArity
    rw [selectRankNParityZ_eq_flatten]
    have haux : ∀ (d : ℕ) (hd : d ≤ 2 * n - 1),
        (((List.ofFn fun m : Fin d ↦
          if isOcc ⟨m.val, by omega⟩ != isOcc ⟨m.val + 1, by omega⟩ then
            [placeAncZ (M := 2 * n) (N := N) ⟨m.val + 1, by omega⟩]
          else []).flatten).filter fun g ↦ decide (g.arity = 2)).length = 0 ∧
        (((List.ofFn fun m : Fin d ↦
          if isOcc ⟨m.val, by omega⟩ != isOcc ⟨m.val + 1, by omega⟩ then
            [placeAncZ (M := 2 * n) (N := N) ⟨m.val + 1, by omega⟩]
          else []).flatten).filter fun g ↦ decide (g.arity = 1)).length ≤ d := by
      intro d
      induction d with
      | zero => intro _; simp
      | succ d ih =>
        intro hd
        have hsp : (List.ofFn fun m : Fin (d + 1) ↦
            if isOcc ⟨m.val, by omega⟩ != isOcc ⟨m.val + 1, by omega⟩ then
              [placeAncZ (M := 2 * n) (N := N) ⟨m.val + 1, by omega⟩]
            else []).flatten =
            (List.ofFn fun m : Fin d ↦
              if isOcc ⟨m.val, by omega⟩ != isOcc ⟨m.val + 1, by omega⟩ then
                [placeAncZ (M := 2 * n) (N := N) ⟨m.val + 1, by omega⟩]
              else []).flatten ++
            (if isOcc ⟨d, by omega⟩ != isOcc ⟨d + 1, by omega⟩ then
              [placeAncZ (M := 2 * n) (N := N) ⟨d + 1, by omega⟩]
            else []) := by
          rw [List.ofFn_succ', List.concat_eq_append, List.flatten_append, List.flatten_cons,
            List.flatten_nil, List.append_nil]; rfl
        have ihd := ih (by omega)
        rw [hsp, List.filter_append, List.length_append, List.filter_append, List.length_append]
        by_cases hdiff : (isOcc ⟨d, by omega⟩ != isOcc ⟨d + 1, by omega⟩) = true
        · simp only [hdiff, ↓reduceIte, List.filter_cons, List.filter_nil, placeAncZ_arity,
            OfNat.one_ne_ofNat, decide_false, decide_true, Bool.false_eq_true, List.length_cons,
            List.length_nil]
          exact ⟨by omega, by omega⟩
        · have hf : (isOcc ⟨d, by omega⟩ != isOcc ⟨d + 1, by omega⟩) = false :=
            Bool.eq_false_iff.mpr hdiff
          simp only [hf, Bool.false_eq_true, ↓reduceIte, List.filter_nil, List.length_nil,
            add_zero]
          exact ⟨ihd.1, Nat.le_succ_of_le ihd.2⟩
    exact haux (2 * n - 1) le_rfl
  refine ⟨hsteps_arity.1, ?_, ?_⟩
  · unfold countGatesOfArity
    rw [selectRankNCircuitGen_eq_append]
    simp only [List.filter_append, List.length_append]
    change countGatesOfArity _ 2 + countGatesOfArity _ 2 + countGatesOfArity _ 2 = _
    rw [hinit2, hsteps_arity.1, hparZ.1]
    omega
  · unfold countGatesOfArity
    rw [selectRankNCircuitGen_eq_append]
    simp only [List.filter_append, List.length_append]
    change countGatesOfArity _ 1 + countGatesOfArity _ 1 + countGatesOfArity _ 1 ≤ 2 * n
    rw [hsteps_arity.2]
    have h1 := hinit1
    have h2 := hparZ.2
    omega

/-- **Unconditional non-degenerate joint-hypothesis witness for arbitrary interleaved orbitals and
all real angles**: instantiates the generalized LCU-UCC pipeline on `N = 6` spin-orbitals, rank
`n = 2`, strictly interleaved (non-Hartree–Fock) orbitals `occ = ![1, 5]` and `vir = ![0, 3]`
(yielding sorted `active = ![0, 1, 3, 5]`, alternating occupied mask `![false, true, false, true]`,
and nontrivial intermediate Jordan–Wigner `Z`-string on inactive site `4`), jointly witnessing:
1. Injectivity and mutual disjointness of `occ` and `vir`,
   with `isOcc = ![false, true, false, true]` and nontrivial intermediate JW `Z`-site `4`;
2. Nonzero UCC generator `A - A† ≠ 0` on `jwCAR 6`;
3. Exact generalized `Select` gate count (`11` two-qubit gates, `0` extra CNOTs);
4. Exact 1-step padded OAA at `θ = π / 6` (`ucc_lcu_oaa_exact_small_angle_of_disjoint`);
5. Exact 4-step `OAA^4` all-angles application at `θ = 5 * π / 6`
   (`ucc_lcu_oaa_exact_all_angles_of_disjoint`). -/
theorem ucc_lcu_nonHF_witness :
    let occ : Fin 2 → Fin 6 := ![1, 5]
    let vir : Fin 2 → Fin 6 := ![0, 3]
    let hocc : Function.Injective occ := by decide
    let hvir : Function.Injective vir := by decide
    let hdisj : ∀ p q : Fin 2, occ p ≠ vir q := by decide
    let active := activeOfOccVir hocc hvir hdisj
    let isOcc := isOccMask occ active
    let phaseNeg := occVirPhaseBool occ vir active
    let ψ : (Fin 6 → Bool) → ℂ := (ket ![false, true, false, false, false, true]).ofLp
    let U₁ := NormedSpace.exp (((Real.pi / 6 : ℝ) : ℂ) • (jwCAR 6).uccGenerator occ vir)
    let s₁ := uccPauliL1Norm 2 (by decide) (Real.pi / 6)
    let W₁ := lcuWalk (lcuPrepareCircuitL 2 (by decide) (Real.pi / 6)).matrix.1
      (lcuPrepareCircuitR 2 (by decide) (Real.pi / 6)).matrix.1
      (rankNSelectUnitaryGen (by decide) active isOcc phaseNeg)
    let e : (Bool × (Fin (2 * 2) → Bool)) × (Fin 6 → Bool) ≃
      Bool × ((Fin (2 * 2) → Bool) × (Fin 6 → Bool)) :=
      Equiv.prodAssoc Bool (Fin (2 * 2) → Bool) (Fin 6 → Bool)
    let Wpad₁ := (paddingRotation s₁ ⊗ₖ W₁).submatrix e e
    let Rpad := lcuReflect (β := Fin 6 → Bool) (false, fun _ : Fin (2 * 2) ↦ false)
    let ket0 : (Bool × (Fin (2 * 2) → Bool)) → ℂ :=
      (ket (false, fun _ : Fin (2 * 2) ↦ false)).ofLp
    active = ![0, 1, 3, 5] ∧
    isOcc = ![false, true, false, true] ∧
    jwZStringMask active 4 = true ∧
    (jwCAR 6).uccGenerator occ vir ≠ 0 ∧
    countGatesOfArity (selectRankNCircuitGen (by decide) active isOcc phaseNeg) 2 = 11 ∧
    (-(Wpad₁ * Rpad * Wpad₁ᴴ * Rpad * Wpad₁)) *ᵥ kronVec ket0 ψ = kronVec ket0 (U₁ *ᵥ ψ) ∧
    (∃ φ : ℝ, |φ| ≤ Real.pi / 4 ∧
      (NormedSpace.exp ((φ : ℂ) • (jwCAR 6).uccGenerator occ vir)) ^ 4 =
      NormedSpace.exp (((5 * Real.pi / 6 : ℝ) : ℂ) • (jwCAR 6).uccGenerator occ vir) ∧
      uccPauliL1Norm 2 (by decide) φ ≤ 2 ∧
      let sφ := uccPauliL1Norm 2 (by decide) φ
      let Wφ := lcuWalk (lcuPrepareCircuitL 2 (by decide) φ).matrix.1
        (lcuPrepareCircuitR 2 (by decide) φ).matrix.1
        (rankNSelectUnitaryGen (by decide) active isOcc phaseNeg)
      let Wpadφ := (paddingRotation sφ ⊗ₖ Wφ).submatrix e e
      let OAAφ := -(Wpadφ * Rpad * Wpadφᴴ * Rpad * Wpadφ)
      (OAAφ ^ 4) *ᵥ kronVec ket0 ψ =
        kronVec ket0
          ((NormedSpace.exp (((5 * Real.pi / 6 : ℝ) : ℂ) •
            (jwCAR 6).uccGenerator occ vir)) *ᵥ ψ)) := by
  intro occ vir hocc hvir hdisj active isOcc phaseNeg ψ U₁ s₁ W₁ e Wpad₁ Rpad ket0
  have hact_strict := activeOfOccVir_strictMono hocc hvir hdisj
  have hact_eq : active = ![0, 1, 3, 5] := by
    have hmem : ∀ t : Fin (2 * 2), active t ∈ activeOrbitalSet occ vir :=
      activeOfOccVir_mem hocc hvir hdisj
    have hm0 := hmem 0
    have hm1 := hmem 1
    have hm2 := hmem 2
    have hm3 := hmem 3
    rw [mem_activeOrbitalSet_iff] at hm0 hm1 hm2 hm3
    simp only [Fin.exists_fin_two, occ, vir, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at hm0 hm1 hm2 hm3
    have h01 : (active 0).val < (active 1).val := hact_strict (by decide : (0 : Fin 4) < 1)
    have h12 : (active 1).val < (active 2).val := hact_strict (by decide : (1 : Fin 4) < 2)
    have h23 : (active 2).val < (active 3).val := hact_strict (by decide : (2 : Fin 4) < 3)
    have hv0 : (active 0).val = 1 ∨ (active 0).val = 5 ∨ (active 0).val = 0 ∨
        (active 0).val = 3 := by
      rcases hm0 with (h | h) | (h | h) <;> simp [← h]
    have hv1 : (active 1).val = 1 ∨ (active 1).val = 5 ∨ (active 1).val = 0 ∨
        (active 1).val = 3 := by
      rcases hm1 with (h | h) | (h | h) <;> simp [← h]
    have hv2 : (active 2).val = 1 ∨ (active 2).val = 5 ∨ (active 2).val = 0 ∨
        (active 2).val = 3 := by
      rcases hm2 with (h | h) | (h | h) <;> simp [← h]
    have hv3 : (active 3).val = 1 ∨ (active 3).val = 5 ∨ (active 3).val = 0 ∨
        (active 3).val = 3 := by
      rcases hm3 with (h | h) | (h | h) <;> simp [← h]
    funext t
    fin_cases t <;> exact Fin.ext (by simp; omega)
  have hisOcc_eq : isOcc = ![false, true, false, true] := by
    funext t
    dsimp only [isOcc]
    rw [isOccMask_apply, hact_eq]
    fin_cases t <;> decide
  have hjw4 : jwZStringMask active 4 = true := by
    rw [jwZStringMask_eq_decide, hact_eq]
    have hcard : (Finset.univ.filter fun t : Fin (2 * 2) ↦
        (![0, 1, 3, 5] : Fin 4 → Fin 6) t < (4 : Fin 6)).card = 3 := by decide
    rw [hcard]; decide
  have hgen_ne : (jwCAR 6).uccGenerator occ vir ≠ 0 := by
    intro h0
    have hsq := (jwCAR 6).uccGenerator_sq (by decide) hocc hvir hdisj
    rw [h0, zero_pow (by decide)] at hsq
    have hp := jwRankN_projector_eq_sum_of_disjoint (by decide) hocc hvir hdisj
    have hP0 : (jwCAR 6).uccProjector occ vir = 0 := by
      have := congrArg Neg.neg hsq; simpa using this.symm
    rw [hP0] at hp
    have hdiag := congrFun (congrFun hp ![false, true, false, false, false, true])
      ![false, true, false, false, false, true]
    have hterm (zBits : Fin (2 * 2) → Bool)
        (_ : zBits ∈ Finset.univ.filter fun b : Fin (2 * 2) → Bool ↦ Even (boolWeight b)) :
        rankNIZSignGen isOcc zBits * pauliStringMat (rankNIZString active zBits)
          ![false, true, false, false, false, true] ![false, true, false, false, false, true] =
        1 := by
      rw [rankNIZSignGen_eq_pow, hisOcc_eq, pauliStringMat_eq_piKronecker, piKronecker_apply,
        Fin.prod_univ_six]
      have ha0 : rankNIZString active zBits 0 = if zBits 0 = true then .Z else .I := by
        have h := rankNIZString_apply_active hact_strict zBits 0
        change rankNIZString active zBits (active 0) = _ at h
        rwa [show active 0 = 0 from congrFun hact_eq 0] at h
      have ha1 : rankNIZString active zBits 1 = if zBits 1 = true then .Z else .I := by
        have h := rankNIZString_apply_active hact_strict zBits 1
        change rankNIZString active zBits (active 1) = _ at h
        rwa [show active 1 = 1 from congrFun hact_eq 1] at h
      have ha2 : rankNIZString active zBits 3 = if zBits 2 = true then .Z else .I := by
        have h := rankNIZString_apply_active hact_strict zBits 2
        change rankNIZString active zBits (active 2) = _ at h
        rwa [show active 2 = 3 from congrFun hact_eq 2] at h
      have ha3 : rankNIZString active zBits 5 = if zBits 3 = true then .Z else .I := by
        have h := rankNIZString_apply_active hact_strict zBits 3
        change rankNIZString active zBits (active 3) = _ at h
        rwa [show active 3 = 5 from congrFun hact_eq 3] at h
      have hi2 : rankNIZString active zBits 2 = .I :=
        rankNIZString_apply_inactive zBits (fun t => by rw [hact_eq]; fin_cases t <;> decide)
      have hi4 : rankNIZString active zBits 4 = .I :=
        rankNIZString_apply_inactive zBits (fun t => by rw [hact_eq]; fin_cases t <;> decide)
      change ((-1 : ℂ) ^ boolWeight
          (fun t : Fin (2 * 2) ↦ zBits t && (![false, true, false, true] : Fin 4 → Bool) t)) *
          (pauliLetterMat (rankNIZString active zBits 0) false false *
           pauliLetterMat (rankNIZString active zBits 1) true true *
           pauliLetterMat (rankNIZString active zBits 2) false false *
           pauliLetterMat (rankNIZString active zBits 3) false false *
           pauliLetterMat (rankNIZString active zBits 4) false false *
           pauliLetterMat (rankNIZString active zBits 5) true true) = 1
      rw [ha0, ha1, ha2, ha3, hi2, hi4]
      have hw : boolWeight
          (fun t : Fin (2 * 2) ↦ zBits t && (![false, true, false, true] : Fin 4 → Bool) t) =
          (if zBits 1 = true then 1 else 0) + (if zBits 3 = true then 1 else 0) := by
        rw [boolWeight_eq, Finset.card_filter, Fin.sum_univ_four]
        cases zBits 0 <;> cases zBits 1 <;> cases zBits 2 <;> cases zBits 3 <;> decide
      rw [hw]
      cases zBits 0 <;> cases zBits 1 <;> cases zBits 2 <;> cases zBits 3 <;> simp
    simp only [Matrix.zero_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul] at hdiag
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one] at hdiag
    have hpos : 0 < (Finset.univ.filter fun b : Fin (2 * 2) → Bool ↦ Even (boolWeight b)).card :=
      Finset.card_pos.mpr ⟨fun _ ↦ false,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [boolWeight_eq]⟩⟩
    exact absurd hdiag.symm (mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr hpos.ne'))
  have hgc :
      countGatesOfArity (selectRankNCircuitGen (by decide) active isOcc phaseNeg) 2 = 11 := by
    have h := (selectRankNCircuitGen_gate_counts (N := 6) (n := 2) (by decide)
      active isOcc phaseNeg).2.1
    have hjwc : ((List.finRange 6).filter fun m ↦
        decide (∀ t : Fin (2 * 2), active t ≠ m) && jwZStringMask active m).length = 1 := by
      rw [hact_eq]
      simp only [jwZStringMask_eq_decide]
      decide
    rw [h, hjwc]
  have hθ_abs : |Real.pi / 6| ≤ Real.pi / 4 := by
    rw [abs_of_pos (by positivity : (0 : ℝ) < Real.pi / 6)]
    linarith [Real.pi_pos]
  have hoaa₁ := ucc_lcu_oaa_exact_small_angle_of_disjoint (by decide) hocc hvir hdisj hθ_abs ψ
  obtain ⟨φ, hφ_abs, hφ_pow, hφ_s, hφ_all⟩ :=
    ucc_lcu_oaa_exact_all_angles_of_disjoint (by decide) hocc hvir hdisj (5 * Real.pi / 6)
  exact ⟨hact_eq, hisOcc_eq, hjw4, hgen_ne, hgc, hoaa₁, ⟨φ, hφ_abs, hφ_pow, hφ_s, hφ_all ψ⟩⟩

end Papers.arxiv_2302_08679
