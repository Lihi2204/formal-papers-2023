module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiang Li, Hanxiang Shen, Weiguo Gao,
   Yingzhou Li, "Resource Efficient Boolean Function Solver on Quantum Computer",
   arXiv:2310.05013 (v1), https://arxiv.org/abs/2310.05013, DOI:
   https://doi.org/10.22331/q-2024-10-10-1500. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Choose.Sum

import Mathlib.Tactic.Ring

/-!
# W-Cycle Recursive Oracle Capacities and Gate Counts

Exact recursive and closed-form formulas for the equation capacities $N_m^{(\ell)}$ and
$F_m^{(\ell)}$ and the function-controlled gate counts $K_m^{(\ell)}$ and $G_m^{(\ell)}$ of the
W-cycle recursive quantum oracle construction on $m$ ancilla qubits at recursion level $\ell$,
proved under standard Lean axioms.

## Main declarations

- **Recursive subcircuit capacity $N_m^{(\ell)}$**: `uCapacity`, `uCapacity_def`,
  `uCapacity_zero_left`, `uCapacity_succ_zero`, `uCapacity_succ_one`, `uCapacity_one_one`,
  `uCapacity_one_add_two`, `uCapacity_one_of_two_le`, `uCapacity_add_two_add_two`,
  `uCapacity_of_gt`, `uCapacity_rec`, `uCapacity_pascal_rec`, and `thm_Ucapacity`.
- **Recursive oracle capacity $F_m^{(\ell)}$ and table checks**: `oracleCapacity`,
  `oracleCapacity_def`, `oracleCapacity_zero_left`, `oracleCapacity_succ`,
  `oracleCapacity_zero_right`, `oracleCapacity_one`, `oracleCapacity_eq_uCapacity_succ`,
  `cor_oraclecapacity`, and `table1_oracleCapacity_verified`.
- **Recursive subcircuit gate count $K_m^{(\ell)}$**: `uFuncGateCount`, `uFuncGateCount_def`,
  `uFuncGateCount_zero_left`, `uFuncGateCount_succ_zero`, `uFuncGateCount_succ_one`,
  `uFuncGateCount_one_one`, `uFuncGateCount_one_add_two`, `uFuncGateCount_one_of_two_le`,
  `uFuncGateCount_add_two_add_two`, `uFuncGateCount_of_gt`, `uFuncGateCount_rec`,
  `uFuncGateCount_pascal_rec`, and `thm_Udepth`.
- **Recursive oracle gate count $G_m^{(\ell)}$ and threshold analysis**: `oracleFuncGateCount`,
  `oracleFuncGateCount_def`, `oracleFuncGateCount_zero_left`, `oracleFuncGateCount_succ`,
  `oracleFuncGateCount_zero_right`, `oracleFuncGateCount_one`,
  `oracleFuncGateCount_eq_uFuncGateCount_succ`, `cor_oracledepth_repaired`,
  `oracleFuncGateCount_boundary`, `cor_oracledepth_counterexample_2_3`, and
  `cor_oracledepth_counterexample_1_2`.

## Source correspondence

From `main.tex` (`arXiv:2310.05013v1`, Section 3.2):
- `\label{alg:Ucircuit}`, `\label{eq:recursive-formula}`, `\label{eq:recursive-formula2}`:
  `uCapacity`, `uCapacity_rec`, `uCapacity_pascal_rec`.
- `\label{thm:Ucapacity}`: `thm_Ucapacity`.
- `\label{alg:oraclecircuit}`, `\label{cor:oraclecapacity}`,
  `\label{eq:corollary-recursive-formula}`: `oracleCapacity`, `oracleCapacity_eq_uCapacity_succ`,
  `cor_oraclecapacity`.
- `\label{tab:maximum-allowed-equations}`: `table1_oracleCapacity_verified`.
- `\label{thm:Udepth}`: `uFuncGateCount`, `uFuncGateCount_rec`, `uFuncGateCount_pascal_rec`,
  `thm_Udepth`.
- `\label{cor:oracledepth}`: `oracleFuncGateCount`, `oracleFuncGateCount_eq_uFuncGateCount_succ`,
  `cor_oracledepth_repaired`, `oracleFuncGateCount_boundary`,
  `cor_oracledepth_counterexample_2_3`, `cor_oracledepth_counterexample_1_2`.
-/

@[expose] public section

namespace Papers.arxiv_2310_05013

/-! ### Recursive Subcircuit Capacity `uCapacity` -/

/-- Recursive equation capacity $N_m^{(\ell)}$ of the level-$\ell$ W-cycle building-block
subcircuit on $m$ ancilla qubits. -/
def uCapacity : ℕ → ℕ → ℕ
  | 0, _ => 1
  | _ + 1, 0 => 0
  | _ + 1, 1 => 1
  | 1, m + 2 => m + 1
  | ℓ + 2, m + 2 =>
    if ℓ + 2 > m + 2 then uCapacity (m + 2) (m + 2)
    else ∑ j ∈ (Finset.Icc 1 (m + 1)).attach, uCapacity (ℓ + 1) j.1
termination_by ℓ m => (m, ℓ)
decreasing_by
  · exact Prod.Lex.right _ (by omega)
  · have hj := (Finset.mem_Icc.mp j.2).2
    exact Prod.Lex.left _ _ (by omega)

@[simp]
theorem uCapacity_zero_left (m : ℕ) : uCapacity 0 m = 1 := by
  simp [uCapacity]

@[simp]
theorem uCapacity_succ_zero (ℓ : ℕ) : uCapacity (ℓ + 1) 0 = 0 := by
  simp [uCapacity]

@[simp]
theorem uCapacity_succ_one (ℓ : ℕ) : uCapacity (ℓ + 1) 1 = 1 := by
  simp [uCapacity]

/-- Base capacity $N_1^{(1)} = 1$ for a single ancilla qubit at level $1$. -/
theorem uCapacity_one_one : uCapacity 1 1 = 1 :=
  uCapacity_succ_one 0

@[simp]
theorem uCapacity_one_add_two (m : ℕ) : uCapacity 1 (m + 2) = m + 1 := by
  simp [uCapacity]

/-- Level-$1$ subcircuit capacity $N_m^{(1)} = m - 1$ for $m \geq 2$ ancilla qubits. -/
theorem uCapacity_one_of_two_le {m : ℕ} (hm : 2 ≤ m) : uCapacity 1 m = m - 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  simp

/-- Recursive step equation for `uCapacity` at indices `ℓ + 2` and `m + 2`. -/
theorem uCapacity_add_two_add_two (ℓ m : ℕ) :
    uCapacity (ℓ + 2) (m + 2) =
      if ℓ + 2 > m + 2 then uCapacity (m + 2) (m + 2)
      else ∑ j ∈ Finset.Icc 1 (m + 1), uCapacity (ℓ + 1) j := by
  conv_lhs => rw [uCapacity]
  split_ifs
  · rfl
  · exact Finset.sum_attach (Finset.Icc 1 (m + 1)) (uCapacity (ℓ + 1))

/-- Unfolding identity for `uCapacity` across all natural number arguments. -/
theorem uCapacity_def (ℓ m : ℕ) :
    uCapacity ℓ m =
      if ℓ = 0 then 1
      else if m = 0 then 0
      else if m = 1 then 1
      else if ℓ = 1 then m - 1
      else if ℓ > m then uCapacity m m
      else ∑ j ∈ Finset.Icc 1 (m - 1), uCapacity (ℓ - 1) j := by
  rcases ℓ with _ | _ | ℓ <;> rcases m with _ | _ | m <;> simp [uCapacity_add_two_add_two]

/-- Saturation identity $N_m^{(\ell)} = N_m^{(m)}$ whenever $m \geq 1$ and $\ell > m$. -/
theorem uCapacity_of_gt {ℓ m : ℕ} (hm : 1 ≤ m) (hgt : ℓ > m) :
    uCapacity ℓ m = uCapacity m m := by
  rcases eq_or_lt_of_le hm with rfl | hm2
  · obtain ⟨k, rfl⟩ : ∃ k, ℓ = k + 1 := ⟨ℓ - 1, by omega⟩
    simp
  · obtain ⟨k, rfl⟩ : ∃ k, ℓ = k + 2 := ⟨ℓ - 2, by omega⟩
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
    simp [uCapacity_add_two_add_two, hgt]

/-- Recursive sum formula $N_m^{(\ell)} = \sum_{j=1}^{m-1} N_j^{(\ell - 1)}$ for
$2 \leq \ell \leq m$. -/
theorem uCapacity_rec {ℓ m : ℕ} (hℓ : 2 ≤ ℓ) (hle : ℓ ≤ m) :
    uCapacity ℓ m = ∑ j ∈ Finset.Icc 1 (m - 1), uCapacity (ℓ - 1) j := by
  obtain ⟨k, rfl⟩ : ∃ k, ℓ = k + 2 := ⟨ℓ - 2, by omega⟩
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
  rw [uCapacity_add_two_add_two]
  split_ifs
  · omega
  · rfl

/-- Pascal-type recurrence $N_m^{(\ell)} = N_{m-1}^{(\ell-1)} + N_{m-1}^{(\ell)}$ for
$2 \leq \ell \leq m$ and $m \geq 3$. -/
theorem uCapacity_pascal_rec {ℓ m : ℕ} (hℓ : 2 ≤ ℓ) (hle : ℓ ≤ m) (hm : 3 ≤ m) :
    uCapacity ℓ m = uCapacity (ℓ - 1) (m - 1) + uCapacity ℓ (m - 1) := by
  rw [uCapacity_rec hℓ hle]
  have hm1 : m - 1 = (m - 2) + 1 := by omega
  conv_lhs => rw [hm1, Finset.sum_Icc_succ_top (by omega)]
  have hsum : ∑ j ∈ Finset.Icc 1 (m - 2), uCapacity (ℓ - 1) j = uCapacity ℓ (m - 1) := by
    by_cases hle' : ℓ ≤ m - 1
    · rw [uCapacity_rec hℓ hle', show m - 1 - 1 = m - 2 by omega]
    · have hlm : ℓ = m := by omega
      conv_rhs => rw [hlm]
      rw [uCapacity_of_gt (by omega) (by omega), uCapacity_rec (by omega) le_rfl,
        show m - 1 - 1 = m - 2 by omega]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_Icc] at hj
      rw [uCapacity_of_gt hj.1 (by omega)]
      by_cases hjm : j = m - 2
      · subst hjm; rfl
      · exact (uCapacity_of_gt hj.1 (by omega)).symm
  rw [← hm1, hsum, add_comm]

private def capSumPrefix (k n : ℕ) : ℕ :=
  ∑ j ∈ Finset.range n, Nat.choose k j

private lemma capSumPrefix_step (k n : ℕ) :
    capSumPrefix k n + capSumPrefix k (n + 1) = capSumPrefix (k + 1) (n + 1) := by
  unfold capSumPrefix
  rw [Finset.sum_range_succ' (fun j ↦ Nat.choose k j) n,
    Finset.sum_range_succ' (fun j ↦ Nat.choose (k + 1) j) n]
  simp only [Nat.choose_zero_right]
  have hsum : (∑ j ∈ Finset.range n, Nat.choose k j) +
      ∑ j ∈ Finset.range n, Nat.choose k (j + 1) =
      ∑ j ∈ Finset.range n, Nat.choose (k + 1) (j + 1) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Nat.choose_succ_succ, add_comm]
  omega

private lemma capSumPrefix_self (k : ℕ) : capSumPrefix k (k + 1) = 2 ^ k :=
  Nat.sum_range_choose k

/-- Closed-form capacity $N_m^{(\ell)}$ of the level-$\ell$ recursive W-cycle building-block
subcircuit on $m \geq 1$ ancilla qubits for any recursion level $\ell \geq 1$. -/
theorem thm_Ucapacity {ℓ m : ℕ} (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m) :
    uCapacity ℓ m =
      if m = 1 then 1
      else if ℓ ≥ m - 1 then 2 ^ (m - 2)
      else ∑ j ∈ Finset.range (ℓ + 1), Nat.choose (m - 2) j := by
  change uCapacity ℓ m =
    if m = 1 then 1
    else if ℓ ≥ m - 1 then 2 ^ (m - 2)
    else capSumPrefix (m - 2) (ℓ + 1)
  induction m using Nat.strong_induction_on generalizing ℓ with
  | ind m ih =>
    rcases lt_trichotomy m 2 with hm1 | rfl | hm3
    · obtain rfl : m = 1 := by omega
      obtain ⟨a, rfl⟩ : ∃ a, ℓ = a + 1 := ⟨ℓ - 1, by omega⟩
      simp
    · rcases eq_or_lt_of_le hℓ with rfl | hℓ2
      · simp
      · rcases eq_or_lt_of_le (Nat.lt_iff_add_one_le.mp hℓ2) with rfl | hgt
        · rw [show (2 : ℕ) = 0 + 2 from rfl, uCapacity_add_two_add_two]
          simp
        · rw [uCapacity_of_gt (by omega) hgt, show (2 : ℕ) = 0 + 2 from rfl,
            uCapacity_add_two_add_two]
          simp [show (1 : ℕ) ≤ ℓ by omega]
    · obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
      simp only [show ¬ (k + 3 = 1) by omega, ↓reduceIte]
      rcases eq_or_lt_of_le hℓ with rfl | hℓ2
      · rw [uCapacity_one_of_two_le (by omega)]
        simp only [show ¬ (1 ≥ k + 3 - 1) by omega, ↓reduceIte]
        unfold capSumPrefix
        simp [Finset.sum_range_succ, Nat.choose_one_right]
        omega
      · have hle_case : ∀ ℓ', 2 ≤ ℓ' → ℓ' ≤ k + 3 →
            uCapacity ℓ' (k + 3) =
              if ℓ' ≥ k + 3 - 1 then 2 ^ (k + 3 - 2)
              else capSumPrefix (k + 3 - 2) (ℓ' + 1) := by
          intro ℓ' hℓ' hle'
          rw [uCapacity_pascal_rec hℓ' hle' (by omega),
            show k + 3 - 1 = k + 2 by omega, show k + 3 - 2 = k + 1 by omega,
            ih (k + 2) (by omega) (ℓ := ℓ' - 1) (by omega) (by omega),
            ih (k + 2) (by omega) (ℓ := ℓ') (by omega) (by omega)]
          simp only [show ¬ (k + 2 = 1) by omega, ↓reduceIte,
            show k + 2 - 1 = k + 1 by omega, show k + 2 - 2 = k by omega]
          by_cases hge : ℓ' ≥ k + 2
          · simp only [show ℓ' - 1 ≥ k + 1 by omega, show ℓ' ≥ k + 1 by omega,
              show ℓ' ≥ k + 2 by omega, ↓reduceIte, pow_succ]
            omega
          · simp only [show ¬ (ℓ' ≥ k + 2) by omega, ↓reduceIte]
            by_cases heq : ℓ' = k + 1
            · subst heq
              simp only [show ¬ (k + 1 - 1 ≥ k + 1) by omega, show k + 1 ≥ k + 1 by omega,
                ↓reduceIte, show (k + 1 - 1) + 1 = k + 1 by omega,
                show (k + 1) + 1 = k + 2 by omega, capSumPrefix_self k,
                capSumPrefix_self (k + 1), pow_succ]
              omega
            · obtain ⟨a, rfl⟩ : ∃ a, ℓ' = a + 1 := ⟨ℓ' - 1, by omega⟩
              simp only [show ¬ ((a + 1) - 1 ≥ k + 1) by omega, show ¬ (a + 1 ≥ k + 1) by omega,
                ↓reduceIte, show (a + 1 - 1) + 1 = a + 1 by omega,
                show (a + 1) + 1 = a + 2 by omega]
              exact capSumPrefix_step k (a + 1)
        by_cases hgt : ℓ > k + 3
        · have hge : ℓ ≥ k + 3 - 1 := by omega
          rw [uCapacity_of_gt (by omega) hgt, hle_case (k + 3) (by omega) le_rfl]
          simp only [show k + 3 ≥ k + 3 - 1 by omega, hge, ↓reduceIte]
        · exact hle_case ℓ hℓ2 (by omega)

/-! ### Recursive Oracle Capacity `oracleCapacity` -/

/-- Recursive equation capacity $F_m^{(\ell)}$ of the level-$\ell$ W-cycle oracle circuit on $m$
ancilla qubits. -/
def oracleCapacity (ℓ m : ℕ) : ℕ :=
  if ℓ = 0 then 0 else ∑ j ∈ Finset.Icc 1 m, uCapacity (ℓ - 1) j

/-- Definition unfolding lemma for `oracleCapacity`. -/
theorem oracleCapacity_def (ℓ m : ℕ) :
    oracleCapacity ℓ m =
      if ℓ = 0 then 0 else ∑ j ∈ Finset.Icc 1 m, uCapacity (ℓ - 1) j :=
  rfl

@[simp]
theorem oracleCapacity_zero_left (m : ℕ) : oracleCapacity 0 m = 0 := by
  simp [oracleCapacity]

@[simp]
theorem oracleCapacity_succ (ℓ m : ℕ) :
    oracleCapacity (ℓ + 1) m = ∑ j ∈ Finset.Icc 1 m, uCapacity ℓ j := by
  simp [oracleCapacity]

/-- Oracle capacity vanishes when $m = 0$ ancilla qubits are available. -/
theorem oracleCapacity_zero_right (ℓ : ℕ) : oracleCapacity ℓ 0 = 0 := by
  rcases ℓ with _ | ℓ <;> simp

/-- Level-$1$ oracle capacity $F_m^{(1)} = m$ for $m$ ancilla qubits. -/
theorem oracleCapacity_one (m : ℕ) : oracleCapacity 1 m = m := by
  simp

/-- Bridge identity $F_m^{(\ell)} = N_{m+1}^{(\ell)}$ for all $\ell \geq 1$ and $m \geq 1$. -/
theorem oracleCapacity_eq_uCapacity_succ {ℓ m : ℕ} (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m) :
    oracleCapacity ℓ m = uCapacity ℓ (m + 1) := by
  rcases eq_or_lt_of_le hℓ with rfl | hℓ2
  · rw [oracleCapacity_one m, uCapacity_one_of_two_le (by omega)]
    omega
  · obtain ⟨a, rfl⟩ : ∃ a, ℓ = a + 1 := ⟨ℓ - 1, by omega⟩
    rw [oracleCapacity_succ]
    by_cases hle : a + 1 ≤ m + 1
    · rw [uCapacity_rec hℓ2 hle]
      rfl
    · have hgt : a + 1 > m + 1 := by omega
      rw [uCapacity_of_gt (by omega) hgt, uCapacity_rec (by omega) le_rfl,
        show m + 1 - 1 = m by omega]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_Icc] at hj
      rw [uCapacity_of_gt hj.1 (by omega)]
      by_cases hjm : j = m
      · subst hjm; rfl
      · exact (uCapacity_of_gt hj.1 (by omega)).symm

/-- Closed-form oracle capacity $F_m^{(\ell)}$ of the level-$\ell$ W-cycle oracle on $m \geq 1$
ancilla qubits for $\ell \geq 1$. -/
theorem cor_oraclecapacity {ℓ m : ℕ} (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m) :
    oracleCapacity ℓ m =
      if ℓ ≥ m - 1 then 2 ^ (m - 1)
      else ∑ j ∈ Finset.range (ℓ + 1), Nat.choose (m - 1) j := by
  rw [oracleCapacity_eq_uCapacity_succ hℓ hm, thm_Ucapacity hℓ (by omega)]
  simp only [show ¬ (m + 1 = 1) by omega, ↓reduceIte,
    show (m + 1) - 1 = m by omega, show (m + 1) - 2 = m - 1 by omega]
  by_cases hge : ℓ ≥ m
  · simp [hge, show ℓ ≥ m - 1 by omega]
  · simp only [hge, ↓reduceIte]
    by_cases heq : ℓ = m - 1
    · subst heq
      simp [Nat.sum_range_choose (m - 1)]
    · simp [show ¬ (ℓ ≥ m - 1) by omega]

/-- Concrete verification of benchmark entries of the oracle capacity table $F_m^{(\ell)}$ for
$1 \leq \ell, m \leq 10$. -/
theorem table1_oracleCapacity_verified :
    (∀ m, 1 ≤ m → m ≤ 10 → oracleCapacity 1 m = m) ∧
    oracleCapacity 2 4 = 7 ∧
    oracleCapacity 2 5 = 11 ∧
    oracleCapacity 2 10 = 46 ∧
    oracleCapacity 3 5 = 15 ∧
    oracleCapacity 3 10 = 130 ∧
    oracleCapacity 4 10 = 256 ∧
    oracleCapacity 9 10 = 512 := by
  refine ⟨fun m _ _ ↦ oracleCapacity_one m, ?_⟩
  rw [cor_oraclecapacity (by decide) (by decide),
    cor_oraclecapacity (by decide) (by decide),
    cor_oraclecapacity (by decide) (by decide),
    cor_oraclecapacity (by decide) (by decide),
    cor_oraclecapacity (by decide) (by decide),
    cor_oraclecapacity (by decide) (by decide),
    cor_oraclecapacity (by decide) (by decide)]
  decide

/-! ### Recursive Function-Controlled Gate Counts `uFuncGateCount` and `oracleFuncGateCount` -/

/-- Recursive count $K_m^{(\ell)}$ of function-controlled gates in the level-$\ell$ W-cycle
building-block subcircuit on $m$ ancilla qubits. -/
def uFuncGateCount : ℕ → ℕ → ℕ
  | 0, _ => 1
  | _ + 1, 0 => 0
  | _ + 1, 1 => 1
  | 1, m + 2 => 2 * (m + 1)
  | ℓ + 2, m + 2 =>
    if ℓ + 2 > m + 2 then uFuncGateCount (m + 2) (m + 2)
    else 2 * ∑ j ∈ (Finset.Icc 1 (m + 1)).attach, uFuncGateCount (ℓ + 1) j.1
termination_by ℓ m => (m, ℓ)
decreasing_by
  · exact Prod.Lex.right _ (by omega)
  · have hj := (Finset.mem_Icc.mp j.2).2
    exact Prod.Lex.left _ _ (by omega)

@[simp]
theorem uFuncGateCount_zero_left (m : ℕ) : uFuncGateCount 0 m = 1 := by
  simp [uFuncGateCount]

@[simp]
theorem uFuncGateCount_succ_zero (ℓ : ℕ) : uFuncGateCount (ℓ + 1) 0 = 0 := by
  simp [uFuncGateCount]

@[simp]
theorem uFuncGateCount_succ_one (ℓ : ℕ) : uFuncGateCount (ℓ + 1) 1 = 1 := by
  simp [uFuncGateCount]

/-- Base function-controlled gate count $K_1^{(1)} = 1$ for a single ancilla qubit at level $1$. -/
theorem uFuncGateCount_one_one : uFuncGateCount 1 1 = 1 :=
  uFuncGateCount_succ_one 0

@[simp]
theorem uFuncGateCount_one_add_two (m : ℕ) : uFuncGateCount 1 (m + 2) = 2 * (m + 1) := by
  simp [uFuncGateCount]

/-- Level-$1$ subcircuit gate count $K_m^{(1)} = 2(m - 1)$ for $m \geq 2$ ancilla qubits. -/
theorem uFuncGateCount_one_of_two_le {m : ℕ} (hm : 2 ≤ m) :
    uFuncGateCount 1 m = 2 * (m - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  simp

/-- Recursive step equation for `uFuncGateCount` at indices `ℓ + 2` and `m + 2`. -/
theorem uFuncGateCount_add_two_add_two (ℓ m : ℕ) :
    uFuncGateCount (ℓ + 2) (m + 2) =
      if ℓ + 2 > m + 2 then uFuncGateCount (m + 2) (m + 2)
      else 2 * ∑ j ∈ Finset.Icc 1 (m + 1), uFuncGateCount (ℓ + 1) j := by
  conv_lhs => rw [uFuncGateCount]
  split_ifs
  · rfl
  · rw [Finset.sum_attach (Finset.Icc 1 (m + 1)) (uFuncGateCount (ℓ + 1))]

/-- Unfolding identity for `uFuncGateCount` across all natural number arguments. -/
theorem uFuncGateCount_def (ℓ m : ℕ) :
    uFuncGateCount ℓ m =
      if ℓ = 0 then 1
      else if m = 0 then 0
      else if m = 1 then 1
      else if ℓ = 1 then 2 * (m - 1)
      else if ℓ > m then uFuncGateCount m m
      else 2 * ∑ j ∈ Finset.Icc 1 (m - 1), uFuncGateCount (ℓ - 1) j := by
  rcases ℓ with _ | _ | ℓ <;> rcases m with _ | _ | m <;> simp [uFuncGateCount_add_two_add_two]

/-- Saturation identity $K_m^{(\ell)} = K_m^{(m)}$ whenever $m \geq 1$ and $\ell > m$. -/
theorem uFuncGateCount_of_gt {ℓ m : ℕ} (hm : 1 ≤ m) (hgt : ℓ > m) :
    uFuncGateCount ℓ m = uFuncGateCount m m := by
  rcases eq_or_lt_of_le hm with rfl | hm2
  · obtain ⟨k, rfl⟩ : ∃ k, ℓ = k + 1 := ⟨ℓ - 1, by omega⟩
    simp
  · obtain ⟨k, rfl⟩ : ∃ k, ℓ = k + 2 := ⟨ℓ - 2, by omega⟩
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
    simp [uFuncGateCount_add_two_add_two, hgt]

/-- Recursive sum formula $K_m^{(\ell)} = 2 \sum_{j=1}^{m-1} K_j^{(\ell - 1)}$ for
$2 \leq \ell \leq m$. -/
theorem uFuncGateCount_rec {ℓ m : ℕ} (hℓ : 2 ≤ ℓ) (hle : ℓ ≤ m) :
    uFuncGateCount ℓ m = 2 * ∑ j ∈ Finset.Icc 1 (m - 1), uFuncGateCount (ℓ - 1) j := by
  obtain ⟨k, rfl⟩ : ∃ k, ℓ = k + 2 := ⟨ℓ - 2, by omega⟩
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
  rw [uFuncGateCount_add_two_add_two]
  split_ifs
  · omega
  · rfl

/-- Weighted Pascal-type recurrence $K_m^{(\ell)} = K_{m-1}^{(\ell)} + 2 K_{m-1}^{(\ell-1)}$ for
$2 \leq \ell \leq m$ and $m \geq 3$. -/
theorem uFuncGateCount_pascal_rec {ℓ m : ℕ} (hℓ : 2 ≤ ℓ) (hle : ℓ ≤ m) (hm : 3 ≤ m) :
    uFuncGateCount ℓ m =
      uFuncGateCount ℓ (m - 1) + 2 * uFuncGateCount (ℓ - 1) (m - 1) := by
  rw [uFuncGateCount_rec hℓ hle]
  have hm1 : m - 1 = (m - 2) + 1 := by omega
  conv_lhs => rw [hm1, Finset.sum_Icc_succ_top (by omega), mul_add]
  have hsum : 2 * ∑ j ∈ Finset.Icc 1 (m - 2), uFuncGateCount (ℓ - 1) j =
      uFuncGateCount ℓ (m - 1) := by
    by_cases hle' : ℓ ≤ m - 1
    · rw [uFuncGateCount_rec hℓ hle', show m - 1 - 1 = m - 2 by omega]
    · have hlm : ℓ = m := by omega
      conv_rhs => rw [hlm]
      rw [uFuncGateCount_of_gt (by omega) (by omega), uFuncGateCount_rec (by omega) le_rfl,
        show m - 1 - 1 = m - 2 by omega]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_Icc] at hj
      rw [uFuncGateCount_of_gt hj.1 (by omega)]
      by_cases hjm : j = m - 2
      · subst hjm; rfl
      · exact (uFuncGateCount_of_gt hj.1 (by omega)).symm
  rw [← hm1, hsum]

private lemma sum_Icc_one_shift (f : ℕ → ℕ) (n : ℕ) :
    ∑ j ∈ Finset.Icc 1 n, f (j - 1) = ∑ j ∈ Finset.range n, f j := by
  rw [← Finset.Ico_add_one_right_eq_Icc, ← Nat.Ico_zero_eq_range]
  exact Finset.sum_Ico_add_right_sub_eq 0 n 1

private def gateSumPrefix (k n : ℕ) : ℕ :=
  ∑ j ∈ Finset.range n, Nat.choose k j * 2 ^ j

private lemma gateSumPrefix_step (k n : ℕ) :
    gateSumPrefix k (n + 1) + 2 * gateSumPrefix k n = gateSumPrefix (k + 1) (n + 1) := by
  unfold gateSumPrefix
  rw [Finset.sum_range_succ' (fun j ↦ Nat.choose k j * 2 ^ j) n,
    Finset.sum_range_succ' (fun j ↦ Nat.choose (k + 1) j * 2 ^ j) n]
  simp only [Nat.choose_zero_right, pow_zero, mul_one]
  rw [Finset.mul_sum, add_assoc, add_comm 1, ← add_assoc, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Nat.choose_succ_succ, pow_succ]
  ring

private lemma gateSumPrefix_self (k : ℕ) : gateSumPrefix k (k + 1) = 3 ^ k := by
  unfold gateSumPrefix
  have h := (add_pow 2 1 k).symm
  simpa [mul_comm] using h

private lemma gateSumPrefix_succ_self (k : ℕ) : gateSumPrefix k (k + 2) = 3 ^ k := by
  unfold gateSumPrefix
  rw [Finset.sum_range_succ, Nat.choose_succ_self, zero_mul, add_zero]
  exact gateSumPrefix_self k

private lemma gateSumPrefix_lt_self (k : ℕ) : gateSumPrefix k k = 3 ^ k - 2 ^ k := by
  have h := gateSumPrefix_self k
  dsimp only [gateSumPrefix] at h ⊢
  rw [Finset.sum_range_succ, Nat.choose_self, one_mul] at h
  omega

/-- Closed-form function-controlled gate count $K_m^{(\ell)}$ of the level-$\ell$ recursive
W-cycle subcircuit on $m \geq 1$ ancilla qubits for $\ell \geq 1$. -/
theorem thm_Udepth {ℓ m : ℕ} (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m) :
    uFuncGateCount ℓ m =
      if m = 1 then 1
      else if ℓ ≥ m - 1 then 2 * 3 ^ (m - 2)
      else (∑ j ∈ Finset.Icc 1 ℓ, Nat.choose (m - 2) (j - 1) * 2 ^ (j - 1)) +
        ∑ j ∈ Finset.range (ℓ + 1), Nat.choose (m - 2) j * 2 ^ j := by
  simp_rw [sum_Icc_one_shift (fun j ↦ Nat.choose (m - 2) j * 2 ^ j) ℓ]
  change uFuncGateCount ℓ m =
    if m = 1 then 1
    else if ℓ ≥ m - 1 then 2 * 3 ^ (m - 2)
    else gateSumPrefix (m - 2) ℓ + gateSumPrefix (m - 2) (ℓ + 1)
  induction m using Nat.strong_induction_on generalizing ℓ with
  | ind m ih =>
    rcases lt_trichotomy m 2 with hm1 | rfl | hm3
    · obtain rfl : m = 1 := by omega
      obtain ⟨a, rfl⟩ : ∃ a, ℓ = a + 1 := ⟨ℓ - 1, by omega⟩
      simp
    · rcases eq_or_lt_of_le hℓ with rfl | hℓ2
      · simp
      · rcases eq_or_lt_of_le (Nat.lt_iff_add_one_le.mp hℓ2) with rfl | hgt
        · rw [show (2 : ℕ) = 0 + 2 from rfl, uFuncGateCount_add_two_add_two]
          simp
        · rw [uFuncGateCount_of_gt (by omega) hgt, show (2 : ℕ) = 0 + 2 from rfl,
            uFuncGateCount_add_two_add_two]
          simp [show (1 : ℕ) ≤ ℓ by omega]
    · obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
      simp only [show ¬ (k + 3 = 1) by omega, ↓reduceIte]
      rcases eq_or_lt_of_le hℓ with rfl | hℓ2
      · rw [uFuncGateCount_one_of_two_le (by omega)]
        simp only [show ¬ (1 ≥ k + 3 - 1) by omega, ↓reduceIte]
        unfold gateSumPrefix
        simp [Finset.sum_range_succ, Nat.choose_one_right]
        omega
      · have hle_case : ∀ ℓ', 2 ≤ ℓ' → ℓ' ≤ k + 3 →
            uFuncGateCount ℓ' (k + 3) =
              if ℓ' ≥ k + 3 - 1 then 2 * 3 ^ (k + 3 - 2)
              else gateSumPrefix (k + 3 - 2) ℓ' + gateSumPrefix (k + 3 - 2) (ℓ' + 1) := by
          intro ℓ' hℓ' hle'
          rw [uFuncGateCount_pascal_rec hℓ' hle' (by omega),
            show k + 3 - 1 = k + 2 by omega, show k + 3 - 2 = k + 1 by omega,
            ih (k + 2) (by omega) (ℓ := ℓ') (by omega) (by omega),
            ih (k + 2) (by omega) (ℓ := ℓ' - 1) (by omega) (by omega)]
          simp only [show ¬ (k + 2 = 1) by omega, ↓reduceIte,
            show k + 2 - 1 = k + 1 by omega, show k + 2 - 2 = k by omega]
          by_cases hge : ℓ' ≥ k + 2
          · simp only [show ℓ' ≥ k + 1 by omega, show ℓ' - 1 ≥ k + 1 by omega,
              show ℓ' ≥ k + 2 by omega, ↓reduceIte, pow_succ]
            ring
          · simp only [show ¬ (ℓ' ≥ k + 2) by omega, ↓reduceIte]
            obtain ⟨a, rfl⟩ : ∃ a, ℓ' = a + 1 := ⟨ℓ' - 1, by omega⟩
            simp only [show (a + 1) - 1 = a by omega, show ¬ (a ≥ k + 1) by omega, ↓reduceIte,
              show (a + 1) + 1 = a + 2 by omega]
            have hleft :
                (if a + 1 ≥ k + 1 then 2 * 3 ^ k
                  else gateSumPrefix k (a + 1) + gateSumPrefix k (a + 2)) =
                gateSumPrefix k (a + 1) + gateSumPrefix k (a + 2) := by
              split_ifs with h
              · obtain rfl : a = k := by omega
                rw [gateSumPrefix_self, gateSumPrefix_succ_self]
                ring
              · rfl
            rw [hleft]
            have hs1 := gateSumPrefix_step k a
            have hs2 := gateSumPrefix_step k (a + 1)
            rw [show a + 1 + 1 = a + 2 from rfl] at hs2
            omega
        by_cases hgt : ℓ > k + 3
        · have hge : ℓ ≥ k + 3 - 1 := by omega
          rw [uFuncGateCount_of_gt (by omega) hgt, hle_case (k + 3) (by omega) le_rfl]
          simp only [show k + 3 ≥ k + 3 - 1 by omega, hge, ↓reduceIte]
        · exact hle_case ℓ hℓ2 (by omega)

/-- Recursive count $G_m^{(\ell)}$ of function-controlled gates in a level-$\ell$ W-cycle oracle
circuit on $m$ ancilla qubits. -/
def oracleFuncGateCount (ℓ m : ℕ) : ℕ :=
  if ℓ = 0 then 0 else 2 * ∑ j ∈ Finset.Icc 1 m, uFuncGateCount (ℓ - 1) j

/-- Definition unfolding lemma for `oracleFuncGateCount`. -/
theorem oracleFuncGateCount_def (ℓ m : ℕ) :
    oracleFuncGateCount ℓ m =
      if ℓ = 0 then 0 else 2 * ∑ j ∈ Finset.Icc 1 m, uFuncGateCount (ℓ - 1) j :=
  rfl

@[simp]
theorem oracleFuncGateCount_zero_left (m : ℕ) : oracleFuncGateCount 0 m = 0 := by
  simp [oracleFuncGateCount]

@[simp]
theorem oracleFuncGateCount_succ (ℓ m : ℕ) :
    oracleFuncGateCount (ℓ + 1) m = 2 * ∑ j ∈ Finset.Icc 1 m, uFuncGateCount ℓ j := by
  simp [oracleFuncGateCount]

/-- Oracle gate count vanishes when $m = 0$ ancilla qubits are available. -/
theorem oracleFuncGateCount_zero_right (ℓ : ℕ) : oracleFuncGateCount ℓ 0 = 0 := by
  rcases ℓ with _ | ℓ <;> simp

/-- Level-$1$ oracle function-controlled gate count $G_m^{(1)} = 2m$ for $m$ ancilla qubits. -/
theorem oracleFuncGateCount_one (m : ℕ) : oracleFuncGateCount 1 m = 2 * m := by
  simp

/-- Bridge identity $G_m^{(\ell)} = K_{m+1}^{(\ell)}$ for all $\ell \geq 1$ and $m \geq 1$. -/
theorem oracleFuncGateCount_eq_uFuncGateCount_succ {ℓ m : ℕ} (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m) :
    oracleFuncGateCount ℓ m = uFuncGateCount ℓ (m + 1) := by
  rcases eq_or_lt_of_le hℓ with rfl | hℓ2
  · rw [oracleFuncGateCount_one m, uFuncGateCount_one_of_two_le (by omega)]
    omega
  · obtain ⟨a, rfl⟩ : ∃ a, ℓ = a + 1 := ⟨ℓ - 1, by omega⟩
    rw [oracleFuncGateCount_succ]
    by_cases hle : a + 1 ≤ m + 1
    · rw [uFuncGateCount_rec hℓ2 hle]
      rfl
    · have hgt : a + 1 > m + 1 := by omega
      rw [uFuncGateCount_of_gt (by omega) hgt, uFuncGateCount_rec (by omega) le_rfl,
        show m + 1 - 1 = m by omega]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_Icc] at hj
      rw [uFuncGateCount_of_gt hj.1 (by omega)]
      by_cases hjm : j = m
      · subst hjm; rfl
      · exact (uFuncGateCount_of_gt hj.1 (by omega)).symm

/-- Repaired closed-form function-controlled gate count $G_m^{(\ell)}$ of a level-$\ell$ recursive
oracle circuit on $m \geq 1$ ancilla qubits for $\ell \geq 1$, with saturation threshold
$\ell \geq m$. -/
theorem cor_oracledepth_repaired {ℓ m : ℕ} (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m) :
    oracleFuncGateCount ℓ m =
      if ℓ ≥ m then 2 * 3 ^ (m - 1)
      else (∑ j ∈ Finset.Icc 1 ℓ, Nat.choose (m - 1) (j - 1) * 2 ^ (j - 1)) +
        ∑ j ∈ Finset.range (ℓ + 1), Nat.choose (m - 1) j * 2 ^ j := by
  have hm1 : ¬ (m + 1 = 1) := by omega
  rw [oracleFuncGateCount_eq_uFuncGateCount_succ hℓ hm, thm_Udepth hℓ (by omega)]
  simp only [hm1, ↓reduceIte, show (m + 1) - 1 = m by omega, show (m + 1) - 2 = m - 1 by omega]

/-- Exact boundary value $G_m^{(m-1)} = 2 \cdot 3^{m-1} - 2^{m-1} < 2 \cdot 3^{m-1}$ for
$m \geq 2$, showing why the literal threshold $\ell \geq m - 1$ fails at $\ell = m - 1$. -/
theorem oracleFuncGateCount_boundary {m : ℕ} (hm : 2 ≤ m) :
    oracleFuncGateCount (m - 1) m = 2 * 3 ^ (m - 1) - 2 ^ (m - 1) ∧
      oracleFuncGateCount (m - 1) m < 2 * 3 ^ (m - 1) := by
  rw [cor_oracledepth_repaired (by omega) (by omega)]
  simp only [show ¬ (m - 1 ≥ m) by omega, ↓reduceIte,
    sum_Icc_one_shift (fun j ↦ Nat.choose (m - 1) j * 2 ^ j) (m - 1),
    show m - 1 + 1 = m by omega]
  change gateSumPrefix (m - 1) (m - 1) + gateSumPrefix (m - 1) m =
      2 * 3 ^ (m - 1) - 2 ^ (m - 1) ∧
    gateSumPrefix (m - 1) (m - 1) + gateSumPrefix (m - 1) m < 2 * 3 ^ (m - 1)
  have hm_eq : gateSumPrefix (m - 1) m = gateSumPrefix (m - 1) ((m - 1) + 1) := by
    congr 1; omega
  rw [hm_eq, gateSumPrefix_lt_self (m - 1), gateSumPrefix_self (m - 1)]
  have hpow_le : 2 ^ (m - 1) ≤ 3 ^ (m - 1) := Nat.pow_le_pow_left (by omega) (m - 1)
  have hpow_ge : 2 ≤ 2 ^ (m - 1) := by
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  omega

/-- Counterexample $(\ell, m) = (2, 3)$ to the literal saturation threshold $\ell \geq m - 1$:
$G_3^{(2)} = 14 \neq 18 = 2 \cdot 3^{3-1}$. -/
theorem cor_oracledepth_counterexample_2_3 :
    oracleFuncGateCount 2 3 = 14 ∧ oracleFuncGateCount 2 3 ≠ 2 * 3 ^ (3 - 1) := by
  rw [cor_oracledepth_repaired (by decide) (by decide)]
  decide

/-- Counterexample $(\ell, m) = (1, 2)$ to the literal saturation threshold $\ell \geq m - 1$:
$G_2^{(1)} = 4 \neq 6 = 2 \cdot 3^{2-1}$. -/
theorem cor_oracledepth_counterexample_1_2 :
    oracleFuncGateCount 1 2 = 4 ∧ oracleFuncGateCount 1 2 ≠ 2 * 3 ^ (2 - 1) := by
  rw [cor_oracledepth_repaired (by decide) (by decide)]
  decide

end Papers.arxiv_2310_05013
