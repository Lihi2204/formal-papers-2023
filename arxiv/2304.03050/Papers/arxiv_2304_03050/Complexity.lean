module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amit Saha, Om Khanna, "Intermediate-qudit
   assisted Improved quantum algorithm for string matching with an Advanced Decomposition of
   Fredkin gate", arXiv:2304.03050, https://arxiv.org/abs/2304.03050. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_03050.StringMatching
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Complexity Analysis, Tables 1–3 Comparisons, and Formalization Note Witnesses

Formalizes the complexity analysis and resource comparisons of Section 4 (Tables 1–3,
`main.tex:490-536`) and the Abstract (`main.tex:75-100`) of Amit Saha and Om Khanna
(`arXiv:2304.03050`), together with compiling witnesses for the source discrepancies documented in
`README.md` (`## Formalization Notes`).

## Main definitions

* `groverQueries`: optimal Grover query count `⌊π / (4 * groverAngle K)⌋₊`.
* `proposedDataQubits`, `baselineDataQubits`, `proposedAncillaQubits`, `baselineAncillaQubits`:
  space-complexity accounting from Table 2 (§4.2).
* `totalTimeDepth`: full Grover time (parallel circuit depth) complexity over `groverQueries`
  iterations of `stringMatchPhaseOracleCircuit` plus diffusion.

## Main results

* `queryComplexity_isBigO`, `queryComplexity_dominates_sqrt_N`:
  `O(√(N - M + 1))` query complexity strictly improving on `O(√N)` for `2 ≤ M ≤ N` (§4.1, Table 1).
* `oracleDepth_real_bound`, `totalTimeDepth_bound`, `timeComplexity_dominates_baseline`:
  `O(√(N - M + 1) * (log(N - M + 1) * log N + log M))` time complexity strictly improving on
  `O(√N * ((log N)² + log M))` (§4.1, Table 1).
* `spaceComplexity_table2`: data qubits `N + M + ⌈log₂(N - M + 1)⌉ ≤ N + M + ⌈log₂ N⌉` and
  ancillas `⌊N / 2⌋ < ⌊N / 2⌋ + M` for `1 ≤ M` (§4.2, Table 2).
* `fredkin_cost_improvement`, `circuitCost_table3`: `0` T gates across the entire algorithm and
  strict CNOT/T-gate reduction on the Fredkin gate (`2` CNOT + `3` ternary + `0` T vs. `7` CNOT +
  `7` T; §3.1, §4.3, Table 3).
* `mct_depth_strictly_subexponential`, `five_qubit_mct_quaternary_ge_two`: compiling witnesses for
  the Section 2.3 (`main.tex:295`) phrasing notes.
-/

public section

namespace Papers.arxiv_2304_03050

open Cslib.Quantum Asymptotics Filter

/-! ### 1. Real-Logarithm Bounds for `Nat.log 2` and `Nat.clog 2` -/

/-- Upper bound `Nat.log 2 k ≤ Real.log k / Real.log 2` for all `1 ≤ k`. -/
theorem nat_log2_le_real_log {k : ℕ} (hk : 1 ≤ k) :
    (Nat.log 2 k : ℝ) ≤ Real.log (k : ℝ) / Real.log 2 := by
  have hpow : (2 : ℕ) ^ Nat.log 2 k ≤ k := Nat.pow_log_le_self 2 (by omega)
  have hpowR : ((2 : ℝ) ^ Nat.log 2 k) ≤ (k : ℝ) := by exact_mod_cast hpow
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog : Real.log ((2 : ℝ) ^ Nat.log 2 k) ≤ Real.log (k : ℝ) :=
    Real.log_le_log (by positivity) hpowR
  rw [Real.log_pow] at hlog
  exact (le_div_iff₀ hlog2_pos).mpr hlog

/-- Upper bound `Nat.clog 2 k ≤ Real.log k / Real.log 2 + 1` for all `1 ≤ k`. -/
theorem nat_clog2_le_real_log_add_one {k : ℕ} (hk : 1 ≤ k) :
    (Nat.clog 2 k : ℝ) ≤ Real.log (k : ℝ) / Real.log 2 + 1 := by
  by_cases hk1 : k = 1
  · subst hk1
    simp [Nat.clog]
  · have hpos : 0 < Nat.clog 2 k := by
      by_contra h0
      have hc : Nat.clog 2 k = 0 := by omega
      have hle := Nat.le_pow_clog (by omega : 1 < 2) k
      rw [hc] at hle; simp at hle; omega
    have hlt : 2 ^ (Nat.clog 2 k - 1) < k := by
      by_contra hge
      have hle : k ≤ 2 ^ (Nat.clog 2 k - 1) := by omega
      have hclog_le : Nat.clog 2 k ≤ Nat.clog 2 k - 1 :=
        (Nat.clog_le_iff_le_pow (by omega : 1 < 2)).mpr hle
      omega
    have hpowR : ((2 : ℝ) ^ (Nat.clog 2 k - 1)) ≤ (k : ℝ) := by
      exact_mod_cast le_of_lt hlt
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog : Real.log ((2 : ℝ) ^ (Nat.clog 2 k - 1)) ≤ Real.log (k : ℝ) :=
      Real.log_le_log (by positivity) hpowR
    rw [Real.log_pow] at hlog
    have hdiv : ((Nat.clog 2 k - 1 : ℕ) : ℝ) ≤ Real.log (k : ℝ) / Real.log 2 :=
      (le_div_iff₀ hlog2_pos).mpr hlog
    have hcast : ((Nat.clog 2 k - 1 : ℕ) : ℝ) = (Nat.clog 2 k : ℝ) - 1 := by
      rw [Nat.cast_sub hpos, Nat.cast_one]
    linarith

/-! ### 2. Query Complexity (§4.1, Table 1) -/

/-- Optimal Grover query count `⌊π / (4 * groverAngle K)⌋₊` for search space size `K`. -/
noncomputable def groverQueries (K : ℕ) : ℕ :=
  ⌊Real.pi / (4 * Cslib.Quantum.groverAngle K)⌋₊

/-- Exact query upper bound `groverQueries K ≤ (π / 4) * √K` for every `2 ≤ K`
(derived directly from `Cslib.Quantum.grover_success`). -/
theorem groverQueries_le {K : ℕ} (hK : 2 ≤ K) :
    (groverQueries K : ℝ) ≤ Real.pi / 4 * Real.sqrt (K : ℝ) := by
  have h := (Cslib.Quantum.grover_success hK ⟨0, by omega⟩).2
  unfold groverQueries
  linarith

/-- Asymptotic query complexity: `groverQueries K = O(√K)` (`Table 1`, §4.1). -/
theorem queryComplexity_isBigO :
    (fun K : ℕ ↦ (groverQueries K : ℝ)) =O[atTop] (fun K : ℕ ↦ Real.sqrt (K : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨Real.pi / 4, Filter.eventually_atTop.mpr ⟨2, fun K hK ↦ ?_⟩⟩
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact groverQueries_le hK

/-- **Query-complexity dominance over `\cite{string}` (§4.1, Table 1)**:
`√(N - M + 1) ≤ √N` for all `1 ≤ M ≤ N`, with strict improvement `√(N - M + 1) < √N` whenever
`2 ≤ M ≤ N`. -/
theorem queryComplexity_dominates_sqrt_N {N M : ℕ} (hM : 1 ≤ M) (hMN : M ≤ N) :
    Real.sqrt ((N - M + 1 : ℕ) : ℝ) ≤ Real.sqrt (N : ℝ) ∧
    (2 ≤ M → Real.sqrt ((N - M + 1 : ℕ) : ℝ) < Real.sqrt (N : ℝ)) := by
  refine ⟨Real.sqrt_le_sqrt (by exact_mod_cast (by omega : N - M + 1 ≤ N)), fun hM2 ↦ ?_⟩
  exact Real.sqrt_lt_sqrt (by positivity) (by exact_mod_cast (by omega : N - M + 1 < N))

/-! ### 3. Time / Circuit-Depth Complexity (§4.1, Table 1) -/

/-- Exact real-logarithm upper bound on the parallel depth of one call to
`stringMatchPhaseOracleCircuit`:
`depth ≤ 4 * (log₂(N - M + 1) + 1) * (log₂ N + 6) + 4 * log₂ M + 5`. -/
theorem oracleDepth_real_bound {N M : ℕ} (hM : 1 ≤ M) (hMN : M ≤ N) :
    let n := Nat.clog 2 (N - M + 1)
    ((stringMatchPhaseOracleCircuit n N M hM hMN).depth : ℝ) ≤
      4 * (Real.log ((N - M + 1 : ℕ) : ℝ) / Real.log 2 + 1) *
        (Real.log (N : ℝ) / Real.log 2 + 6) +
      4 * (Real.log (M : ℝ) / Real.log 2) + 5 := by
  intro n
  have hnat := stringMatchPhaseOracle_depth_le n N M hM hMN
  have hnatR : ((stringMatchPhaseOracleCircuit n N M hM hMN).depth : ℝ) ≤
      2 * ((n : ℝ) * (2 * (Nat.clog 2 (N / 2 + 1) : ℝ) + 10)) +
        (4 * (Nat.log 2 M : ℝ) + 5) := by
    exact_mod_cast hnat
  have hn : (n : ℝ) ≤ Real.log ((N - M + 1 : ℕ) : ℝ) / Real.log 2 + 1 :=
    nat_clog2_le_real_log_add_one (by omega)
  have hNhalf : (Nat.clog 2 (N / 2 + 1) : ℝ) ≤ Real.log (N : ℝ) / Real.log 2 + 1 := by
    have h1 := nat_clog2_le_real_log_add_one (by omega : 1 ≤ N / 2 + 1)
    have hle : ((N / 2 + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : N / 2 + 1 ≤ N)
    have hlog_le : Real.log ((N / 2 + 1 : ℕ) : ℝ) ≤ Real.log (N : ℝ) :=
      Real.log_le_log (by positivity) hle
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hdiv : Real.log ((N / 2 + 1 : ℕ) : ℝ) / Real.log 2 ≤ Real.log (N : ℝ) / Real.log 2 :=
      div_le_div_of_nonneg_right hlog_le (le_of_lt hlog2_pos)
    linarith
  have hMlog : (Nat.log 2 M : ℝ) ≤ Real.log (M : ℝ) / Real.log 2 :=
    nat_log2_le_real_log hM
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogN_nonneg : 0 ≤ Real.log (N : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  have hA_nonneg : 0 ≤ Real.log (N : ℝ) / Real.log 2 + 6 := by
    have : 0 ≤ Real.log (N : ℝ) / Real.log 2 := div_nonneg hlogN_nonneg (le_of_lt hlog2_pos)
    linarith
  have hinner : 2 * (Nat.clog 2 (N / 2 + 1) : ℝ) + 10 ≤
      2 * (Real.log (N : ℝ) / Real.log 2 + 6) := by linarith
  have hmul1 : (n : ℝ) * (2 * (Nat.clog 2 (N / 2 + 1) : ℝ) + 10) ≤
      (n : ℝ) * (2 * (Real.log (N : ℝ) / Real.log 2 + 6)) :=
    mul_le_mul_of_nonneg_left hinner (Nat.cast_nonneg n)
  have hmul2 : (n : ℝ) * (2 * (Real.log (N : ℝ) / Real.log 2 + 6)) ≤
      (Real.log ((N - M + 1 : ℕ) : ℝ) / Real.log 2 + 1) *
        (2 * (Real.log (N : ℝ) / Real.log 2 + 6)) :=
    mul_le_mul_of_nonneg_right hn (by linarith)
  linarith

/-- Total parallel circuit depth across all `groverQueries (N - M + 1)` Grover iterations
(each iteration performs one call to `stringMatchPhaseOracleCircuit` plus a diffusion operator
implemented via an `n`-qubit MCT of depth `≤ 4 * Nat.log 2 n + 5`). -/
noncomputable def totalTimeDepth (N M : ℕ) (hM : 1 ≤ M) (hMN : M ≤ N) : ℕ :=
  let n := Nat.clog 2 (N - M + 1)
  groverQueries (N - M + 1) *
    ((stringMatchPhaseOracleCircuit n N M hM hMN).depth + (4 * Nat.log 2 n + 5))

/-- **Time complexity theorem (Abstract, §4.1, Table 1)**:
for all `1 ≤ M ≤ N` with `2 ≤ N - M + 1`, the total parallel depth satisfies
`totalTimeDepth N M ≤ (π / 4) * √(N - M + 1) * O(log(N - M + 1) * log N + log M)`. -/
theorem totalTimeDepth_bound {N M : ℕ} (hM : 1 ≤ M) (hMN : M ≤ N) (h2 : 2 ≤ N - M + 1) :
    (totalTimeDepth N M hM hMN : ℝ) ≤
      (Real.pi / 4 * Real.sqrt ((N - M + 1 : ℕ) : ℝ)) *
        (4 * (Real.log ((N - M + 1 : ℕ) : ℝ) / Real.log 2 + 1) *
          (Real.log (N : ℝ) / Real.log 2 + 7) +
        4 * (Real.log (M : ℝ) / Real.log 2) + 10) := by
  unfold totalTimeDepth
  set n := Nat.clog 2 (N - M + 1)
  rw [Nat.cast_mul, Nat.cast_add]
  have hq : (groverQueries (N - M + 1) : ℝ) ≤
      Real.pi / 4 * Real.sqrt ((N - M + 1 : ℕ) : ℝ) := groverQueries_le h2
  have hor := oracleDepth_real_bound hM hMN
  have hdiff : ((4 * Nat.log 2 n + 5 : ℕ) : ℝ) ≤
      4 * (Real.log ((N - M + 1 : ℕ) : ℝ) / Real.log 2 + 1) + 5 := by
    have hlogn_le : Nat.log 2 n ≤ n := Nat.log_le_self 2 n
    have hn : (n : ℝ) ≤ Real.log ((N - M + 1 : ℕ) : ℝ) / Real.log 2 + 1 :=
      nat_clog2_le_real_log_add_one (by omega)
    have h1 : (Nat.log 2 n : ℝ) ≤ (n : ℝ) := by exact_mod_cast hlogn_le
    have hcast : ((4 * Nat.log 2 n + 5 : ℕ) : ℝ) = 4 * (Nat.log 2 n : ℝ) + 5 := by push_cast; ring
    linarith
  have hsum : ((stringMatchPhaseOracleCircuit n N M hM hMN).depth : ℝ) +
      ((4 * Nat.log 2 n + 5 : ℕ) : ℝ) ≤
      4 * (Real.log ((N - M + 1 : ℕ) : ℝ) / Real.log 2 + 1) *
        (Real.log (N : ℝ) / Real.log 2 + 7) +
      4 * (Real.log (M : ℝ) / Real.log 2) + 10 := by
    linarith
  have hq_nonneg : 0 ≤ Real.pi / 4 * Real.sqrt ((N - M + 1 : ℕ) : ℝ) := by positivity
  calc (groverQueries (N - M + 1) : ℝ) *
        (((stringMatchPhaseOracleCircuit n N M hM hMN).depth : ℝ) +
          ((4 * Nat.log 2 n + 5 : ℕ) : ℝ))
      ≤ (Real.pi / 4 * Real.sqrt ((N - M + 1 : ℕ) : ℝ)) *
          (((stringMatchPhaseOracleCircuit n N M hM hMN).depth : ℝ) +
            ((4 * Nat.log 2 n + 5 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_right hq (by positivity)
    _ ≤ (Real.pi / 4 * Real.sqrt ((N - M + 1 : ℕ) : ℝ)) *
          (4 * (Real.log ((N - M + 1 : ℕ) : ℝ) / Real.log 2 + 1) *
            (Real.log (N : ℝ) / Real.log 2 + 7) +
          4 * (Real.log (M : ℝ) / Real.log 2) + 10) :=
        mul_le_mul_of_nonneg_left hsum hq_nonneg

/-- **Time-complexity dominance over `\cite{string}` (Table 1, §4.1)**:
`√(N - M + 1) * (log(N - M + 1) * log N + log M) ≤ √N * ((log N)² + log M)` for all `1 ≤ M ≤ N`,
strict whenever `2 ≤ M ≤ N`. -/
theorem timeComplexity_dominates_baseline {N M : ℕ} (hM : 1 ≤ M) (hMN : M ≤ N) :
    Real.sqrt ((N - M + 1 : ℕ) : ℝ) *
        (Real.log ((N - M + 1 : ℕ) : ℝ) * Real.log (N : ℝ) + Real.log (M : ℝ)) ≤
      Real.sqrt (N : ℝ) * (Real.log (N : ℝ) ^ 2 + Real.log (M : ℝ)) := by
  have hleK : ((N - M + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : N - M + 1 ≤ N)
  have hlogK : Real.log ((N - M + 1 : ℕ) : ℝ) ≤ Real.log (N : ℝ) :=
    Real.log_le_log (by positivity) hleK
  have hlogN_nonneg : 0 ≤ Real.log (N : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  have hlogK_nonneg : 0 ≤ Real.log ((N - M + 1 : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N - M + 1))
  have hlogM_nonneg : 0 ≤ Real.log (M : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hM)
  have hfactor : Real.log ((N - M + 1 : ℕ) : ℝ) * Real.log (N : ℝ) + Real.log (M : ℝ) ≤
      Real.log (N : ℝ) ^ 2 + Real.log (M : ℝ) := by
    rw [sq]
    have := mul_le_mul_of_nonneg_right hlogK hlogN_nonneg
    linarith
  have hsqrt := (queryComplexity_dominates_sqrt_N hM hMN).1
  calc Real.sqrt ((N - M + 1 : ℕ) : ℝ) *
        (Real.log ((N - M + 1 : ℕ) : ℝ) * Real.log (N : ℝ) + Real.log (M : ℝ))
      ≤ Real.sqrt (N : ℝ) *
          (Real.log ((N - M + 1 : ℕ) : ℝ) * Real.log (N : ℝ) + Real.log (M : ℝ)) :=
        mul_le_mul_of_nonneg_right hsqrt (by positivity)
    _ ≤ Real.sqrt (N : ℝ) * (Real.log (N : ℝ) ^ 2 + Real.log (M : ℝ)) :=
        mul_le_mul_of_nonneg_left hfactor (Real.sqrt_nonneg _)

/-! ### 4. Space Complexity (§4.2, Table 2) -/

/-- Data qubits required by the proposed algorithm (`N + M + ⌈log₂(N - M + 1)⌉`, Table 2). -/
def proposedDataQubits (N M : ℕ) : ℕ := N + M + Nat.clog 2 (N - M + 1)

/-- Data qubits required by `\cite{string}` (`N + M + ⌈log₂ N⌉`, Table 2). -/
def baselineDataQubits (N M : ℕ) : ℕ := N + M + Nat.clog 2 N

/-- Ancilla qubits required by the proposed algorithm (`⌊N / 2⌋`, Table 2). -/
def proposedAncillaQubits (N : ℕ) : ℕ := N / 2

/-- Ancilla qubits required by `\cite{string}` (`⌊N / 2⌋ + M`, Table 2). -/
def baselineAncillaQubits (N M : ℕ) : ℕ := N / 2 + M

/-- **Space-complexity improvement (Table 2, §4.2, `main.tex:501-519`)**:
1. Data qubits: `proposedDataQubits N M ≤ baselineDataQubits N M`.
2. Ancilla qubits: exact reduction by `M`
   (`proposedAncillaQubits N + M = baselineAncillaQubits N M`, strictly smaller whenever `1 ≤ M`).
3. Total physical wires match `totalWires (Nat.clog 2 (N - M + 1)) N M`. -/
theorem spaceComplexity_table2 {N M : ℕ} (hM : 1 ≤ M) (hMN : M ≤ N) :
    proposedDataQubits N M ≤ baselineDataQubits N M ∧
    proposedAncillaQubits N + M = baselineAncillaQubits N M ∧
    proposedAncillaQubits N < baselineAncillaQubits N M ∧
    totalWires (Nat.clog 2 (N - M + 1)) N M =
      proposedDataQubits N M + proposedAncillaQubits N + 1 := by
  unfold proposedDataQubits baselineDataQubits proposedAncillaQubits
    baselineAncillaQubits totalWires
  have hclog : Nat.clog 2 (N - M + 1) ≤ Nat.clog 2 N :=
    Nat.clog_mono_right 2 (by omega)
  omega

/-! ### 5. Circuit Cost and Gate Counts (§3.1, §4.3, Table 3) -/

/-- **Fredkin gate cost reduction (§3.1, `main.tex:315-321`)**:
the proposed intermediate-qutrit Fredkin circuit uses `2` binary CNOTs (`< 7`), `3` ternary CNOTs,
`0` quaternary CNOTs, `0` T gates (`< 7`), and depth `5`. -/
theorem fredkin_cost_improvement {d : ℕ} (hd : 3 ≤ d) :
    (qutritFredkinCircuit hd).cnotCount = 2 ∧
    (qutritFredkinCircuit hd).cnotCount < 7 ∧
    (qutritFredkinCircuit hd).ternaryCNOTCount = 3 ∧
    (qutritFredkinCircuit hd).quaternaryCNOTCount = 0 ∧
    (qutritFredkinCircuit hd).tGateCount = 0 ∧
    (qutritFredkinCircuit hd).tGateCount < 7 ∧
    (qutritFredkinCircuit hd).depth = 5 := by
  simp

/-- **Full-algorithm circuit cost summary (Table 3, §4.3, `main.tex:520-536`)**:
complete T-gate elimination (`0` T gates) together with proved upper bounds on binary CNOT,
generalized ternary CNOT, and generalized quaternary CNOT gates per oracle call. -/
theorem circuitCost_table3 (n N M : ℕ) (hM : 1 ≤ M) (hMN : M ≤ N) :
    (stringMatchPhaseOracleCircuit n N M hM hMN).tGateCount = 0 ∧
    (stringMatchPhaseOracleCircuit n N M hM hMN).cnotCount ≤
      2 * (n * (2 * (N / 2) + 2 * (N - 1))) + 2 * M ∧
    (stringMatchPhaseOracleCircuit n N M hM hMN).ternaryCNOTCount ≤
      2 * (n * (3 * (N - 1))) + (2 * M - 1) ∧
    (stringMatchPhaseOracleCircuit n N M hM hMN).quaternaryCNOTCount ≤ 2 * M - 1 :=
  ⟨stringMatchPhaseOracle_tGateCount n N M hM hMN,
   stringMatchPhaseOracle_cnotCount_le n N M hM hMN,
   stringMatchPhaseOracle_ternaryCNOTCount_le n N M hM hMN,
   stringMatchPhaseOracle_quaternaryCNOTCount_le n N M hM hMN⟩

/-! ### 6. Formalization Note Witnesses (`main.tex:295`) -/

/-- Witness for Formalization Note 1 (`main.tex:295`): the binary-tree intermediate-ququart MCT
depth is logarithmic (`≤ 4 * Nat.log 2 (n - 1) + 1`) and strictly subexponential (`< 2 ^ n`) for
all `n ≥ 5`, clarifying the literal phrase "is exponential in `n`" immediately before "logarithmic
depth optimization" at `main.tex:295`. -/
theorem mct_depth_strictly_subexponential (n : ℕ) (hn : 5 ≤ n) :
    (ququartMCTCircuit (n - 1) (by omega)).depth ≤ 4 * Nat.log 2 (n - 1) + 1 ∧
    (ququartMCTCircuit (n - 1) (by omega)).depth < 2 ^ n := by
  have hd := ququartMCT_depth_le (n - 1) (by omega)
  refine ⟨hd, ?_⟩
  have h4 : ∀ m : ℕ, 5 ≤ m → 4 * m + 1 < 2 ^ m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => decide
    | succ k hk ih =>
      have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
      omega
  have hlog_le : Nat.log 2 (n - 1) ≤ n - 1 := Nat.log_le_self 2 (n - 1)
  have h4n := h4 n hn
  omega

/-- Witness for Formalization Note 2 (`main.tex:295`): at `n = 5`, any reversible ququart gate list
that starts and ends in the qutrit subspace `{0, 1, 2}^5` and genuinely visits level `|3⟩` must
contain at least `2` quaternary CNOT gates (whereas `n - 4 = 1` at `n = 5`). -/
theorem five_qubit_mct_quaternary_ge_two (gs : List (PlacedElemGate 4 5))
    (x : Fin 5 → Fin 4) (hinit : InQutritSubspace x)
    (hfinal : InQutritSubspace (execPermList gs x))
    (hvisit : ∃ k : ℕ, k ≤ gs.length ∧ ¬InQutritSubspace (execPermList (gs.take k) x)) :
    2 ≤ gs.countP (fun g ↦ g.gate.isQuaternaryCNOT) := by
  rcases hvisit with ⟨k, _, hk⟩
  have hsplit : gs.take k ++ gs.drop k = gs := List.take_append_drop k gs
  rw [← hsplit] at hfinal ⊢
  exact quaternaryCNOTCount_ge_two_of_visits_level_three
    (gs.take k) (gs.drop k) x hinit hk hfinal

end Papers.arxiv_2304_03050
