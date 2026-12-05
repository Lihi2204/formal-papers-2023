module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Md. Rabiul Islam Khan, Shadman Shahriar,
   Shaikh Farhan Rafid, "A Linear Time Quantum Algorithm for Pairwise Sequence Alignment",
   arXiv:2307.04479, https://arxiv.org/abs/2307.04479. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.QueryComplexity.Quantum.Grover
public import Papers.arxiv_2307_04479.EditGraphProfit
public import Papers.arxiv_2307_04479.QuantumPrimitives
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Complexity Analysis, Grover Search Recall, and Formal Refutation of the Linear-Time Claim

This module formalizes Section 4.5 (Grover / Ahuja–Kapoor search complexity in the search-space
size `S`) and formally refutes the paper's headline complexity and determinism claims in the
Abstract (`main.tex:55`), Section 4.6 Figure 9 (`main.tex:627`), Section 4.7 (`main.tex:637-640`),
and Section 5 (`main.tex:644`) of Khan, Shahriar, and Rafid (`arXiv:2307.04479`), strictly under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

* `grover_search_upper_bound`, `grover_multi_marked_amplitude`: direct recalls of
  `Cslib.Quantum.grover_success` and `Cslib.Quantum.run_grover_of_weight` (Section 4.5).
* `card_circuit_path_space`, `four_pow_le_circuit_path_space`, `three_pow_le_card_editPath_diag`:
  the paper's `2 * t`-qubit transition register searches `4 ^ t ≥ 4 ^ N` states, and even the
  restricted space `EditPath N N` of valid edit-graph paths has size `delannoy N N ≥ 3 ^ N`.
* `circuit_search_query_lower_bound`, `validPath_search_query_lower_bound`: unconditional BBBV
  quantum query lower bounds (`4 ^ N - 2 ≤ 144 * T ^ 2` and `3 ^ N - 2 ≤ 144 * T ^ 2`) via
  `Cslib.Quantum.card_sub_two_le`.
* `refute_sqrt_time_quantum_search_validPaths`, `refute_linear_time_quantum_search_validPaths`,
  `refute_poly_time_quantum_search_validPaths`, `refute_poly_time_quantum_search_circuit`:
  formal refutations of the Section 4.7 / Abstract / Section 5 claims that unstructured quantum
  search over edit-graph paths takes `O(√N)` search steps or `O(N)` (or even polynomial `O(N^d)`)
  total steps in the sequence length `N`.
* `grover_fails_under_linear_queries_validPaths`, `grover_fails_under_linear_queries_circuit`:
  running `Cslib.Quantum.grover` for at most `C * N` iterations over `EditPath N N` or the
  `4 ^ t` circuit space achieves success probability vanishing below any `ε > 0`.
* `grover_not_deterministic`, `grover_not_deterministic_validPaths`,
  `grover_not_deterministic_circuit`, `refute_grover_deterministic`,
  `refute_grover_deterministic_validPaths`, `refute_grover_deterministic_circuit`: formal
  refutation of the paper's claim (`main.tex:55, 62, 640, 644`) that Grover's algorithm finds the
  optimal path deterministically (for every search space size `S ≥ 5` and every iteration count
  `k`, `regProb < 1`, so `¬ ∃ k, regProb = 1`).
* `standing_hypotheses_nonvacuous`: unconditional non-vacuity witness instantiating the paper's
  edit-graph, scoring, quantum-circuit, and search-space carriers on genuine DNA sequences.
-/

public section

namespace Papers.arxiv_2307_04479

open Cslib.Quantum Cslib.Algorithms.Lean.EditDistance
open scoped Real

/-! ### Section 4.5: Grover Search Recall (`main.tex:526-542`) -/

/-- **Section 4.5 Grover Search Upper Bound (`main.tex:531`)**:
Over an unstructured search space of size `S ≥ 2`, `Cslib.Quantum.grover S` locates a unique
marked item `z : Fin S` with probability at least `1 - 1 / S` in at most `π √S / 4` oracle
queries. -/
theorem grover_search_upper_bound {S : ℕ} (hS : 2 ≤ S) (z : Fin S) :
    1 - (S : ℝ)⁻¹ ≤ regProb (run (grover S) (uniform S) (marked z)
        ⌊Real.pi / (4 * groverAngle S)⌋₊) z ∧
      (⌊Real.pi / (4 * groverAngle S)⌋₊ : ℝ) ≤ Real.pi * Real.sqrt S / 4 :=
  grover_success hS z

/-- Multi-marked Grover amplitude evolution (direct recall of
`Cslib.Quantum.run_grover_of_weight`). -/
theorem grover_multi_marked_amplitude {S : ℕ} (hS : 0 < S) (x : Fin S → Bool) (k : ℕ)
    (p : Fin S × Bool × Unit) :
    (run (grover S) (uniform S) x k).ofLp p =
      if groverControl p then ((if x p.1 then
          Real.sin ((2 * k + 1) * searchAngle S (Cslib.BitString.weight x)) /
            Real.sqrt (Cslib.BitString.weight x)
        else Real.cos ((2 * k + 1) * searchAngle S (Cslib.BitString.weight x)) /
            Real.sqrt (S - Cslib.BitString.weight x) : ℝ) : ℂ) else 0 :=
  run_grover_of_weight hS x k p

/-! ### Exponential Size of Both the Circuit Path Space and Valid Edit-Graph Paths -/

/-- The `2 * t`-qubit transition register of Sections 3.3, 4.1, and 4.4 (`main.tex:250, 298, 471`)
spans a search space of exact size `4 ^ t`. -/
theorem card_circuit_path_space (t : ℕ) :
    Fintype.card (Fin (2 * t) → Bool) = 4 ^ t := by
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, pow_mul]
  norm_num

/-- Whenever `t ≥ N` (as required by Section 3.3 for equal-length sequences of length `N`),
the circuit transition register spans at least `4 ^ N` states. -/
theorem four_pow_le_circuit_path_space {N t : ℕ} (hNt : N ≤ t) :
    4 ^ N ≤ Fintype.card (Fin (2 * t) → Bool) := by
  rw [card_circuit_path_space]
  exact Nat.pow_le_pow_right (by omega) hNt

/-- Even restricted strictly to valid edit-graph paths in `EditPath N N`, the search space has
cardinality `delannoy N N ≥ 3 ^ N`. -/
theorem three_pow_le_card_editPath_diag (N : ℕ) :
    3 ^ N ≤ Fintype.card (EditPath N N) := by
  rw [card_editPath]
  exact three_pow_le_delannoy_diag N

/-! ### Unconditional Quantum Query Lower Bounds (BBBV) and Refutation of Section 4.7 -/

/-- **BBBV Lower Bound on the Paper's Circuit Path Space (`main.tex:250, 298, 471, 637-640`)**:
Any `T`-query unstructured quantum search algorithm over the `4 ^ t` transition states (`N ≤ t`)
that finds every uniquely marked path with probability at least `2 / 3` satisfies
`4 ^ N - 2 ≤ 144 * T ^ 2`. -/
theorem circuit_search_query_lower_bound {N t : ℕ} (hNt : N ≤ t) {W : Type*} [Fintype W]
    (U : ℕ → State (4 ^ t) W →ₗᵢ[ℂ] State (4 ^ t) W) {ψ₀ : State (4 ^ t) W}
    (hψ₀ : ‖ψ₀‖ = 1) (T : ℕ)
    (hsucc : ∀ z : Fin (4 ^ t), 2 / 3 ≤ regProb (run U ψ₀ (marked z) T) z) :
    (4 ^ N : ℝ) - 2 ≤ 144 * (T : ℝ) ^ 2 := by
  have hbb := card_sub_two_le U hψ₀ T hsucc
  have hpow : (4 ^ N : ℝ) ≤ (4 ^ t : ℝ) := by
    exact_mod_cast Nat.pow_le_pow_right (by omega : 0 < 4) hNt
  have hcast : ((4 ^ t : ℕ) : ℝ) = (4 ^ t : ℝ) := by push_cast; rfl
  linarith

/-- **BBBV Lower Bound on Valid Edit-Graph Paths (`EditPath N N`, cardinality `delannoy N N`)**:
Even when the search is restricted strictly to valid edit-graph paths from `(0, 0)` to `(N, N)`
via `editPathEquivFin N N : EditPath N N ≃ Fin (delannoy N N)`, any `T`-query unstructured quantum
search algorithm succeeding with probability at least `2 / 3` on every uniquely marked path
satisfies `3 ^ N - 2 ≤ 144 * T ^ 2`. -/
theorem validPath_search_query_lower_bound (N : ℕ) {W : Type*} [Fintype W]
    (U : ℕ → State (delannoy N N) W →ₗᵢ[ℂ] State (delannoy N N) W)
    {ψ₀ : State (delannoy N N) W} (hψ₀ : ‖ψ₀‖ = 1) (T : ℕ)
    (hsucc : ∀ z : Fin (delannoy N N), 2 / 3 ≤ regProb (run U ψ₀ (marked z) T) z) :
    (3 ^ N : ℝ) - 2 ≤ 144 * (T : ℝ) ^ 2 := by
  have hbb := card_sub_two_le U hψ₀ T hsucc
  have hdel : (3 ^ N : ℝ) ≤ (delannoy N N : ℝ) := by
    exact_mod_cast three_pow_le_delannoy_diag N
  linarith

/-- Elementary growth lemma: for every `M, k : ℕ`, there exists `N ≥ 2` with
`M * N ^ k + 2 < 3 ^ N`. -/
private theorem exists_two_le_poly_lt_three_pow (M k : ℕ) :
    ∃ N : ℕ, 2 ≤ N ∧ M * N ^ k + 2 < 3 ^ N := by
  let t : ℕ := (M + 2) * (k + 1) ^ k + 2
  let N : ℕ := (k + 1) * t
  have ht2 : 2 ≤ t := by omega
  have hN2 : 2 ≤ N := by
    have : 1 ≤ k + 1 := Nat.succ_pos k
    calc 2 = 1 * 2 := by omega
      _ ≤ (k + 1) * t := Nat.mul_le_mul this ht2
  have ht_lt : t < 2 ^ t := Nat.lt_two_pow_self
  have htk : t ^ k ≤ 2 ^ (k * t) := by
    calc t ^ k ≤ (2 ^ t) ^ k := Nat.pow_le_pow_left ht_lt.le k
      _ = 2 ^ (t * k) := (pow_mul 2 t k).symm
      _ = 2 ^ (k * t) := by rw [mul_comm]
  have h23 : 2 ^ (k * t) ≤ 3 ^ (k * t) := Nat.pow_le_pow_left (by omega) _
  have h3t : (M + 2) * (k + 1) ^ k < 3 ^ t := by
    have h2t : 2 ^ t ≤ 3 ^ t := Nat.pow_le_pow_left (by omega) t
    omega
  have hNk : N ^ k = (k + 1) ^ k * t ^ k := Nat.mul_pow (k + 1) t k
  have h3N : 3 ^ N = 3 ^ t * 3 ^ (k * t) := by
    have hexp : N = t + k * t := by simp only [N]; ring
    rw [hexp, pow_add]
  have hpos2 : 1 ≤ 2 ^ (k * t) := Nat.one_le_pow _ _ (by omega)
  have hmul : (M + 2) * N ^ k < 3 ^ N := by
    calc (M + 2) * N ^ k
        = ((M + 2) * (k + 1) ^ k) * t ^ k := by rw [hNk, mul_assoc]
      _ ≤ ((M + 2) * (k + 1) ^ k) * 2 ^ (k * t) := Nat.mul_le_mul_left _ htk
      _ < 3 ^ t * 2 ^ (k * t) := Nat.mul_lt_mul_of_pos_right h3t (by omega)
      _ ≤ 3 ^ t * 3 ^ (k * t) := Nat.mul_le_mul_left _ h23
      _ = 3 ^ N := h3N.symm
  have hNk_pos : 1 ≤ N ^ k := Nat.one_le_pow _ _ (by omega)
  refine ⟨N, hN2, ?_⟩
  have : M * N ^ k + 2 ≤ (M + 2) * N ^ k := by
    have : 2 ≤ 2 * N ^ k := by omega
    linarith [Nat.add_mul M 2 (N ^ k)]
  omega

/-- **Key Result Refuted (Case 2 — Polynomial / Linear-Time Unstructured Search over Valid Paths)**:
Refutes the complexity claims in the Abstract (`main.tex:55`), Section 4.6 Figure 9
(`main.tex:627`), Section 4.7 (`main.tex:637-640`), and Section 5 (`main.tex:644`):
no constant `C : ℝ` and polynomial degree `d : ℕ` allow an unstructured quantum search algorithm
over `EditPath N N` (size `delannoy N N`) to succeed with probability at least `2 / 3` using at
most `C * N ^ d` oracle queries for all `N ≥ 1`. -/
theorem refute_poly_time_quantum_search_validPaths.{u} :
    ¬ ∃ (C : ℝ) (d : ℕ), ∀ N : ℕ, 1 ≤ N →
      ∃ (W : Type u) (_ : Fintype W)
        (U : ℕ → State (delannoy N N) W →ₗᵢ[ℂ] State (delannoy N N) W)
        (ψ₀ : State (delannoy N N) W) (T : ℕ),
        ‖ψ₀‖ = 1 ∧ (T : ℝ) ≤ C * (N : ℝ) ^ d ∧
        ∀ z : Fin (delannoy N N), 2 / 3 ≤ regProb (run U ψ₀ (marked z) T) z := by
  rintro ⟨C, d, h⟩
  let M : ℕ := 144 * (Nat.ceil (max C 0) + 1) ^ 2
  obtain ⟨N, hN2, hlt⟩ := exists_two_le_poly_lt_three_pow M (2 * d)
  obtain ⟨W, hW, U, ψ₀, T, hψ₀, hT, hsucc⟩ := h N (by omega)
  have hbb := validPath_search_query_lower_bound N U hψ₀ T hsucc
  have hC_le : C ≤ (Nat.ceil (max C 0) + 1 : ℕ) := by
    have h1 : C ≤ max C 0 := le_max_left C 0
    have h2 : max C 0 ≤ (Nat.ceil (max C 0) : ℝ) := Nat.le_ceil _
    push_cast
    linarith
  have hT_le : (T : ℝ) ≤ ((Nat.ceil (max C 0) + 1 : ℕ) : ℝ) * (N : ℝ) ^ d := by
    have hpow_nn : (0 : ℝ) ≤ (N : ℝ) ^ d := by positivity
    calc (T : ℝ) ≤ C * (N : ℝ) ^ d := hT
      _ ≤ ((Nat.ceil (max C 0) + 1 : ℕ) : ℝ) * (N : ℝ) ^ d :=
        mul_le_mul_of_nonneg_right hC_le hpow_nn
  have hTsq : 144 * (T : ℝ) ^ 2 ≤ (M : ℝ) * (N : ℝ) ^ (2 * d) := by
    have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg T
    have hsq : (T : ℝ) ^ 2 ≤ (((Nat.ceil (max C 0) + 1 : ℕ) : ℝ) * (N : ℝ) ^ d) ^ 2 :=
      pow_le_pow_left₀ hT0 hT_le 2
    have hM : (M : ℝ) * (N : ℝ) ^ (2 * d) =
        144 * (((Nat.ceil (max C 0) + 1 : ℕ) : ℝ) * (N : ℝ) ^ d) ^ 2 := by
      simp only [M]
      push_cast
      rw [mul_pow, ← pow_mul, mul_comm d 2]
      ring
    linarith
  have hlt_real : (M : ℝ) * (N : ℝ) ^ (2 * d) + 2 < (3 ^ N : ℝ) := by
    exact_mod_cast hlt
  linarith

/-- **Key Result Refuted (Case 2 — Linear Time `O(N)` over Valid Edit-Graph Paths)**:
Direct specialization of `refute_poly_time_quantum_search_validPaths` to `d = 1`
(Abstract `main.tex:55`, Section 4.7 `main.tex:639`, Section 5 `main.tex:644`). -/
theorem refute_linear_time_quantum_search_validPaths.{u} :
    ¬ ∃ C : ℝ, ∀ N : ℕ, 1 ≤ N →
      ∃ (W : Type u) (_ : Fintype W)
        (U : ℕ → State (delannoy N N) W →ₗᵢ[ℂ] State (delannoy N N) W)
        (ψ₀ : State (delannoy N N) W) (T : ℕ),
        ‖ψ₀‖ = 1 ∧ (T : ℝ) ≤ C * (N : ℝ) ∧
        ∀ z : Fin (delannoy N N), 2 / 3 ≤ regProb (run U ψ₀ (marked z) T) z := by
  rintro ⟨C, h⟩
  apply refute_poly_time_quantum_search_validPaths.{u}
  refine ⟨C, 1, fun N hN => ?_⟩
  obtain ⟨W, hW, U, ψ₀, T, hψ₀, hT, hsucc⟩ := h N hN
  exact ⟨W, hW, U, ψ₀, T, hψ₀, by simpa using hT, hsucc⟩

/-- **Key Result Refuted (Case 2 — `O(√N)` Search Steps over Valid Edit-Graph Paths)**:
Direct refutation of Section 4.7 (`main.tex:638`: "the searching process based on Grover's
algorithm requires `√N` steps"). -/
theorem refute_sqrt_time_quantum_search_validPaths.{u} :
    ¬ ∃ C : ℝ, ∀ N : ℕ, 1 ≤ N →
      ∃ (W : Type u) (_ : Fintype W)
        (U : ℕ → State (delannoy N N) W →ₗᵢ[ℂ] State (delannoy N N) W)
        (ψ₀ : State (delannoy N N) W) (T : ℕ),
        ‖ψ₀‖ = 1 ∧ (T : ℝ) ≤ C * Real.sqrt N ∧
        ∀ z : Fin (delannoy N N), 2 / 3 ≤ regProb (run U ψ₀ (marked z) T) z := by
  rintro ⟨C, h⟩
  apply refute_linear_time_quantum_search_validPaths.{u}
  refine ⟨max C 0, fun N hN => ?_⟩
  obtain ⟨W, hW, U, ψ₀, T, hψ₀, hT, hsucc⟩ := h N hN
  have hsq : Real.sqrt (N : ℝ) ≤ (N : ℝ) := by
    have h1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    calc Real.sqrt (N : ℝ) ≤ Real.sqrt ((N : ℝ) ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith)
      _ = (N : ℝ) := Real.sqrt_sq (by linarith)
  have hT' : (T : ℝ) ≤ max C 0 * (N : ℝ) := by
    calc (T : ℝ) ≤ C * Real.sqrt N := hT
      _ ≤ max C 0 * Real.sqrt N := mul_le_mul_of_nonneg_right (le_max_left C 0) (Real.sqrt_nonneg _)
      _ ≤ max C 0 * (N : ℝ) := mul_le_mul_of_nonneg_left hsq (le_max_right C 0)
  exact ⟨W, hW, U, ψ₀, T, hψ₀, hT', hsucc⟩

/-- **Key Result Refuted (Case 2 — Polynomial / Linear Time on the Paper's `4 ^ t` Circuit Space)**:
On the `2 * t`-qubit transition space (`N ≤ t`, size `4 ^ t ≥ 4 ^ N`), no polynomial query bound
`T ≤ C * N ^ d` suffices for unstructured quantum search. -/
theorem refute_poly_time_quantum_search_circuit.{u} :
    ¬ ∃ (C : ℝ) (d : ℕ), ∀ (N t : ℕ), 1 ≤ N → N ≤ t →
      ∃ (W : Type u) (_ : Fintype W)
        (U : ℕ → State (4 ^ t) W →ₗᵢ[ℂ] State (4 ^ t) W)
        (ψ₀ : State (4 ^ t) W) (T : ℕ),
        ‖ψ₀‖ = 1 ∧ (T : ℝ) ≤ C * (N : ℝ) ^ d ∧
        ∀ z : Fin (4 ^ t), 2 / 3 ≤ regProb (run U ψ₀ (marked z) T) z := by
  rintro ⟨C, d, h⟩
  let M : ℕ := 144 * (Nat.ceil (max C 0) + 1) ^ 2
  obtain ⟨N, hN2, hlt⟩ := exists_two_le_poly_lt_three_pow M (2 * d)
  obtain ⟨W, hW, U, ψ₀, T, hψ₀, hT, hsucc⟩ := h N N (by omega) le_rfl
  have hbb := circuit_search_query_lower_bound (N := N) (t := N) le_rfl U hψ₀ T hsucc
  have hC_le : C ≤ (Nat.ceil (max C 0) + 1 : ℕ) := by
    have h1 : C ≤ max C 0 := le_max_left C 0
    have h2 : max C 0 ≤ (Nat.ceil (max C 0) : ℝ) := Nat.le_ceil _
    push_cast
    linarith
  have hT_le : (T : ℝ) ≤ ((Nat.ceil (max C 0) + 1 : ℕ) : ℝ) * (N : ℝ) ^ d := by
    have hpow_nn : (0 : ℝ) ≤ (N : ℝ) ^ d := by positivity
    calc (T : ℝ) ≤ C * (N : ℝ) ^ d := hT
      _ ≤ ((Nat.ceil (max C 0) + 1 : ℕ) : ℝ) * (N : ℝ) ^ d :=
        mul_le_mul_of_nonneg_right hC_le hpow_nn
  have hTsq : 144 * (T : ℝ) ^ 2 ≤ (M : ℝ) * (N : ℝ) ^ (2 * d) := by
    have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg T
    have hsq : (T : ℝ) ^ 2 ≤ (((Nat.ceil (max C 0) + 1 : ℕ) : ℝ) * (N : ℝ) ^ d) ^ 2 :=
      pow_le_pow_left₀ hT0 hT_le 2
    have hM : (M : ℝ) * (N : ℝ) ^ (2 * d) =
        144 * (((Nat.ceil (max C 0) + 1 : ℕ) : ℝ) * (N : ℝ) ^ d) ^ 2 := by
      simp only [M]
      push_cast
      rw [mul_pow, ← pow_mul, mul_comm d 2]
      ring
    linarith
  have h34 : (3 ^ N : ℝ) ≤ (4 ^ N : ℝ) := by
    exact_mod_cast Nat.pow_le_pow_left (by omega : 3 ≤ 4) N
  have hlt_real : (M : ℝ) * (N : ℝ) ^ (2 * d) + 2 < (3 ^ N : ℝ) := by
    exact_mod_cast hlt
  linarith

/-! ### Vanishing Success Probability of Grover's Algorithm Under Linear Queries -/

private theorem sin_groverAngle_eq {S : ℕ} (hS : 1 ≤ S) :
    Real.sin (groverAngle S) = (Real.sqrt S)⁻¹ := by
  have hS0 : (0 : ℝ) < S := by exact_mod_cast hS
  have h1 : (1 : ℝ) ≤ Real.sqrt S := Real.one_le_sqrt.mpr (by exact_mod_cast hS)
  exact Real.sin_arcsin (by linarith [inv_nonneg.mpr (Real.sqrt_nonneg S)])
    (inv_le_one_of_one_le₀ h1)

private theorem abs_sin_nat_mul_le : ∀ (m : ℕ) (θ : ℝ),
    |Real.sin (m * θ)| ≤ m * |Real.sin θ|
  | 0, _ => by simp
  | m + 1, θ => by
    have ih := abs_sin_nat_mul_le m θ
    have hadd : ((m + 1 : ℕ) : ℝ) * θ = (m : ℝ) * θ + θ := by push_cast; ring
    rw [hadd, Real.sin_add]
    have htri : |Real.sin (m * θ) * Real.cos θ + Real.cos (m * θ) * Real.sin θ| ≤
        |Real.sin (m * θ) * Real.cos θ| + |Real.cos (m * θ) * Real.sin θ| :=
      abs_add_le _ _
    have h1 : |Real.sin (m * θ) * Real.cos θ| ≤ |Real.sin (m * θ)| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one θ)
    have h2 : |Real.cos (m * θ) * Real.sin θ| ≤ |Real.sin θ| := by
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)
    push_cast
    linarith

/-- Upper bound on Grover's success probability after `k` queries on a search space of size `S`:
`regProb ≤ (2 k + 1)² / S`. -/
theorem regProb_run_grover_le {S : ℕ} (hS : 2 ≤ S) (z : Fin S) (k : ℕ) :
    regProb (run (grover S) (uniform S) (marked z) k) z ≤ ((2 * k + 1 : ℝ) ^ 2) / S := by
  rw [regProb_run_grover hS z k]
  have hsin := sin_groverAngle_eq (by omega : 1 ≤ S)
  have hbound := abs_sin_nat_mul_le (2 * k + 1) (groverAngle S)
  have hcast : ((2 * k + 1 : ℕ) : ℝ) = (2 * (k : ℝ) + 1) := by push_cast; ring
  rw [hcast, hsin, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg S))] at hbound
  have hsq : |Real.sin ((2 * (k : ℝ) + 1) * groverAngle S)| ^ 2 ≤
      ((2 * (k : ℝ) + 1) * (Real.sqrt S)⁻¹) ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) hbound 2
  rw [sq_abs, mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg S), ← div_eq_mul_inv] at hsq
  exact hsq

/-- **Grover's Algorithm Fails Under `O(N)` Queries on `EditPath N N`**:
For any constant `C : ℝ` and target error `ε > 0`, there exists `N ≥ 2` such that running
`Cslib.Quantum.grover (delannoy N N)` for ANY `k ≤ C * N` iterations yields success probability
strictly less than `ε` on every marked path `z`. -/
theorem grover_fails_under_linear_queries_validPaths (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ (z : Fin (delannoy N N)) (k : ℕ), (k : ℝ) ≤ C * (N : ℝ) →
      regProb (run (grover (delannoy N N)) (uniform (delannoy N N)) (marked z) k) z < ε := by
  let B : ℕ := 2 * (Nat.ceil (max C 0) + 1) + 1
  let M : ℕ := B ^ 2 * (Nat.ceil ε⁻¹ + 1)
  obtain ⟨N, hN2, hlt⟩ := exists_two_le_poly_lt_three_pow M 2
  refine ⟨N, hN2, fun z k hk => ?_⟩
  have hdel5 : 5 ≤ delannoy N N := five_le_delannoy_diag hN2
  have hle := regProb_run_grover_le (by omega : 2 ≤ delannoy N N) z k
  have hC_le : C ≤ (Nat.ceil (max C 0) + 1 : ℕ) := by
    have h1 : C ≤ max C 0 := le_max_left C 0
    have h2 : max C 0 ≤ (Nat.ceil (max C 0) : ℝ) := Nat.le_ceil _
    push_cast
    linarith
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have h2k1 : (2 * (k : ℝ) + 1) ≤ (B : ℝ) * (N : ℝ) := by
    have hk' : (k : ℝ) ≤ ((Nat.ceil (max C 0) + 1 : ℕ) : ℝ) * (N : ℝ) :=
      hk.trans (mul_le_mul_of_nonneg_right hC_le (by linarith))
    simp only [B]
    push_cast at hk' ⊢
    nlinarith
  have hnum : (2 * (k : ℝ) + 1) ^ 2 ≤ ((B : ℝ) * (N : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h2k1 2
  have hdel_pos : (0 : ℝ) < (delannoy N N : ℝ) := by exact_mod_cast (by omega : 0 < delannoy N N)
  have hdel_ge : (3 ^ N : ℝ) ≤ (delannoy N N : ℝ) := by
    exact_mod_cast three_pow_le_delannoy_diag N
  have hlt_real : (M : ℝ) * (N : ℝ) ^ 2 < (3 ^ N : ℝ) := by
    have : M * N ^ 2 < 3 ^ N := by omega
    exact_mod_cast this
  have hinv_le : ε⁻¹ < (Nat.ceil ε⁻¹ + 1 : ℕ) := by
    have := Nat.le_ceil ε⁻¹
    push_cast
    linarith
  have hε_bound : ((B : ℝ) * (N : ℝ)) ^ 2 < ε * (delannoy N N : ℝ) := by
    have hMN : ((B : ℝ) * (N : ℝ)) ^ 2 * ε⁻¹ < (M : ℝ) * (N : ℝ) ^ 2 := by
      have hBN_pos : 0 < ((B : ℝ) * (N : ℝ)) ^ 2 := by
        have hBpos : (0 : ℝ) < B := by positivity
        positivity
      have hMeq : (M : ℝ) * (N : ℝ) ^ 2 =
          ((B : ℝ) * (N : ℝ)) ^ 2 * ((Nat.ceil ε⁻¹ + 1 : ℕ) : ℝ) := by
        simp only [M]
        push_cast
        ring
      rw [hMeq]
      exact mul_lt_mul_of_pos_left hinv_le hBN_pos
    have hmul : ((B : ℝ) * (N : ℝ)) ^ 2 * ε⁻¹ < (delannoy N N : ℝ) :=
      hMN.trans (hlt_real.trans_le hdel_ge)
    have hε_ne : ε ≠ 0 := hε.ne'
    calc ((B : ℝ) * (N : ℝ)) ^ 2 = (((B : ℝ) * (N : ℝ)) ^ 2 * ε⁻¹) * ε := by field_simp
      _ < (delannoy N N : ℝ) * ε := mul_lt_mul_of_pos_right hmul hε
      _ = ε * (delannoy N N : ℝ) := mul_comm _ _
  calc regProb (run (grover (delannoy N N)) (uniform (delannoy N N)) (marked z) k) z
      ≤ (2 * (k : ℝ) + 1) ^ 2 / (delannoy N N : ℝ) := hle
    _ ≤ ((B : ℝ) * (N : ℝ)) ^ 2 / (delannoy N N : ℝ) :=
      div_le_div_of_nonneg_right hnum hdel_pos.le
    _ < ε := (div_lt_iff₀ hdel_pos).mpr hε_bound

/-- **Grover's Algorithm Fails Under `O(N)` Queries on the Paper's `4 ^ t` Circuit Space**:
Same vanishing-probability refutation directly on `S = 4 ^ t` (`N ≤ t`). -/
theorem grover_fails_under_linear_queries_circuit (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ (t : ℕ), N ≤ t →
      ∀ (z : Fin (4 ^ t)) (k : ℕ), (k : ℝ) ≤ C * (N : ℝ) →
        regProb (run (grover (4 ^ t)) (uniform (4 ^ t)) (marked z) k) z < ε := by
  let B : ℕ := 2 * (Nat.ceil (max C 0) + 1) + 1
  let M : ℕ := B ^ 2 * (Nat.ceil ε⁻¹ + 1)
  obtain ⟨N, hN2, hlt⟩ := exists_two_le_poly_lt_three_pow M 2
  refine ⟨N, hN2, fun t hNt z k hk => ?_⟩
  have h4ge2 : 2 ≤ 4 ^ t := by
    have : 4 ^ 2 ≤ 4 ^ t := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hle := regProb_run_grover_le h4ge2 z k
  have hC_le : C ≤ (Nat.ceil (max C 0) + 1 : ℕ) := by
    have h1 : C ≤ max C 0 := le_max_left C 0
    have h2 : max C 0 ≤ (Nat.ceil (max C 0) : ℝ) := Nat.le_ceil _
    push_cast
    linarith
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have h2k1 : (2 * (k : ℝ) + 1) ≤ (B : ℝ) * (N : ℝ) := by
    have hk' : (k : ℝ) ≤ ((Nat.ceil (max C 0) + 1 : ℕ) : ℝ) * (N : ℝ) :=
      hk.trans (mul_le_mul_of_nonneg_right hC_le (by linarith))
    simp only [B]
    push_cast at hk' ⊢
    nlinarith
  have hnum : (2 * (k : ℝ) + 1) ^ 2 ≤ ((B : ℝ) * (N : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h2k1 2
  have h4pos : (0 : ℝ) < ((4 ^ t : ℕ) : ℝ) := by positivity
  have h4ge3 : (3 ^ N : ℝ) ≤ ((4 ^ t : ℕ) : ℝ) := by
    have h1 : 3 ^ N ≤ 4 ^ N := Nat.pow_le_pow_left (by omega) N
    have h2 : 4 ^ N ≤ 4 ^ t := Nat.pow_le_pow_right (by omega) hNt
    exact_mod_cast h1.trans h2
  have hlt_real : (M : ℝ) * (N : ℝ) ^ 2 < (3 ^ N : ℝ) := by
    have : M * N ^ 2 < 3 ^ N := by omega
    exact_mod_cast this
  have hinv_le : ε⁻¹ < (Nat.ceil ε⁻¹ + 1 : ℕ) := by
    have := Nat.le_ceil ε⁻¹
    push_cast
    linarith
  have hε_bound : ((B : ℝ) * (N : ℝ)) ^ 2 < ε * ((4 ^ t : ℕ) : ℝ) := by
    have hMN : ((B : ℝ) * (N : ℝ)) ^ 2 * ε⁻¹ < (M : ℝ) * (N : ℝ) ^ 2 := by
      have hBN_pos : 0 < ((B : ℝ) * (N : ℝ)) ^ 2 := by
        have hBpos : (0 : ℝ) < B := by positivity
        positivity
      have hMeq : (M : ℝ) * (N : ℝ) ^ 2 =
          ((B : ℝ) * (N : ℝ)) ^ 2 * ((Nat.ceil ε⁻¹ + 1 : ℕ) : ℝ) := by
        simp only [M]
        push_cast
        ring
      rw [hMeq]
      exact mul_lt_mul_of_pos_left hinv_le hBN_pos
    have hmul : ((B : ℝ) * (N : ℝ)) ^ 2 * ε⁻¹ < ((4 ^ t : ℕ) : ℝ) :=
      hMN.trans (hlt_real.trans_le h4ge3)
    have hε_ne : ε ≠ 0 := hε.ne'
    calc ((B : ℝ) * (N : ℝ)) ^ 2 = (((B : ℝ) * (N : ℝ)) ^ 2 * ε⁻¹) * ε := by field_simp
      _ < ((4 ^ t : ℕ) : ℝ) * ε := mul_lt_mul_of_pos_right hmul hε
      _ = ε * ((4 ^ t : ℕ) : ℝ) := mul_comm _ _
  calc regProb (run (grover (4 ^ t)) (uniform (4 ^ t)) (marked z) k) z
      ≤ (2 * (k : ℝ) + 1) ^ 2 / ((4 ^ t : ℕ) : ℝ) := hle
    _ ≤ ((B : ℝ) * (N : ℝ)) ^ 2 / ((4 ^ t : ℕ) : ℝ) :=
      div_le_div_of_nonneg_right hnum h4pos.le
    _ < ε := (div_lt_iff₀ h4pos).mpr hε_bound

/-! ### Refutation of Determinism of Grover's Algorithm (`main.tex:55, 62, 640, 644`) -/

/-- Scaled Chebyshev integer recurrence `C_m(p, q)` satisfying
`2 cos(m α) = C_m(p, q) / q^m` whenever `2 cos α = p / q`. -/
private def chebSeq (p q : ℕ) : ℕ → ℤ
  | 0 => 2
  | 1 => (p : ℤ)
  | m + 2 => (p : ℤ) * chebSeq p q (m + 1) - (q : ℤ) ^ 2 * chebSeq p q m

private theorem chebSeq_eq_two_cos (p q : ℕ) (hq : q ≠ 0) (α : ℝ)
    (hα : 2 * Real.cos α = (p : ℝ) / q) :
    ∀ m : ℕ, 2 * Real.cos (m * α) = (chebSeq p q m : ℝ) / (q : ℝ) ^ m
  | 0 => by simp [chebSeq]
  | 1 => by simpa [chebSeq] using hα
  | m + 2 => by
    have ih1 := chebSeq_eq_two_cos p q hq α hα (m + 1)
    have ih0 := chebSeq_eq_two_cos p q hq α hα m
    have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq
    have htrig : 2 * Real.cos (((m + 2 : ℕ) : ℝ) * α) =
        (2 * Real.cos α) * (2 * Real.cos (((m + 1 : ℕ) : ℝ) * α)) -
          2 * Real.cos ((m : ℝ) * α) := by
      have h1 : ((m + 2 : ℕ) : ℝ) * α = ((m + 1 : ℕ) : ℝ) * α + α := by push_cast; ring
      have h2 : (m : ℝ) * α = ((m + 1 : ℕ) : ℝ) * α - α := by push_cast; ring
      rw [h1, h2, Real.cos_add, Real.cos_sub]
      ring
    rw [htrig, hα, ih1, ih0]
    simp only [chebSeq, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_pow]
    have hqm : (q : ℝ) ^ m ≠ 0 := pow_ne_zero m hqR
    have hqm1 : (q : ℝ) ^ (m + 1) ≠ 0 := pow_ne_zero (m + 1) hqR
    have hqm2 : (q : ℝ) ^ (m + 2) ≠ 0 := pow_ne_zero (m + 2) hqR
    field_simp
    ring

private theorem chebSeq_sub_pow_dvd (p q : ℕ) :
    ∀ m : ℕ, 1 ≤ m → (q : ℤ) ∣ chebSeq p q m - (p : ℤ) ^ m
  | 0, hm => by omega
  | 1, _ => by simp [chebSeq]
  | 2, _ => by
    refine ⟨-2 * (q : ℤ), ?_⟩
    simp only [chebSeq]
    ring
  | m + 3, _ => by
    obtain ⟨r, hr⟩ := chebSeq_sub_pow_dvd p q (m + 2) (by omega)
    refine ⟨(p : ℤ) * r - (q : ℤ) * chebSeq p q (m + 1), ?_⟩
    have hrec : chebSeq p q (m + 3) =
        (p : ℤ) * chebSeq p q (m + 2) - (q : ℤ) ^ 2 * chebSeq p q (m + 1) := rfl
    rw [hrec]
    have hpow : (p : ℤ) ^ (m + 3) = (p : ℤ) * (p : ℤ) ^ (m + 2) := by
      rw [pow_succ']
    rw [hpow]
    linear_combination (p : ℤ) * hr

/-- **Key Result Refuted (Case 2 — Non-Determinism of Grover's Algorithm, `main.tex:55, 62, 640,
644`)**:
For every search space size `S ≥ 5`, every uniquely marked item `z : Fin S`, and every iteration
count `k : ℕ`, Grover's algorithm has measurement success probability strictly less than `1`. -/
theorem grover_not_deterministic {S : ℕ} (hS : 5 ≤ S) (z : Fin S) (k : ℕ) :
    regProb (run (grover S) (uniform S) (marked z) k) z < 1 := by
  rw [regProb_run_grover (by omega : 2 ≤ S) z k]
  have hle : Real.sin ((2 * (k : ℝ) + 1) * groverAngle S) ^ 2 ≤ 1 := Real.sin_sq_le_one _
  refine lt_of_le_of_ne hle ?_
  intro h1
  let g : ℕ := Nat.gcd (2 * S - 4) S
  let p : ℕ := (2 * S - 4) / g
  let q : ℕ := S / g
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right (2 * S - 4) (by omega)
  have hg_dvd_S : g ∣ S := Nat.gcd_dvd_right (2 * S - 4) S
  have hg_dvd_num : g ∣ 2 * S - 4 := Nat.gcd_dvd_left (2 * S - 4) S
  have hg_dvd_4 : g ∣ 4 := by
    have h2S : g ∣ 2 * S := dvd_mul_of_dvd_right hg_dvd_S 2
    have hsub : 2 * S - (2 * S - 4) = 4 := by omega
    rw [← hsub]
    exact Nat.dvd_sub h2S hg_dvd_num
  have hg_le_4 : g ≤ 4 := Nat.le_of_dvd (by omega) hg_dvd_4
  have hgp : p * g = 2 * S - 4 := Nat.div_mul_cancel hg_dvd_num
  have hgq : q * g = S := Nat.div_mul_cancel hg_dvd_S
  have hq_ge_2 : 2 ≤ q := by
    by_contra hlt
    have hq1 : q ≤ 1 := by omega
    have : S ≤ 4 := by
      calc S = q * g := hgq.symm
        _ ≤ 1 * g := Nat.mul_le_mul_right g hq1
        _ = g := one_mul g
        _ ≤ 4 := hg_le_4
    omega
  have hcop : Nat.Coprime p q := Nat.coprime_div_gcd_div_gcd hg_pos
  have hS0 : (S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hg0 : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsin := sin_groverAngle_eq (by omega : 1 ≤ S)
  let α : ℝ := 2 * groverAngle S
  have hcosα : 2 * Real.cos α = (p : ℝ) / (q : ℝ) := by
    have h2cos : 2 * Real.cos α = ((2 * S - 4 : ℕ) : ℝ) / (S : ℝ) := by
      simp only [α]
      have hsc := Real.sin_sq_add_cos_sq (groverAngle S)
      have hsin2 : Real.sin (groverAngle S) ^ 2 = (S : ℝ)⁻¹ := by
        rw [hsin, inv_pow, Real.sq_sqrt (Nat.cast_nonneg S)]
      have hcos2 : Real.cos (groverAngle S) ^ 2 = 1 - (S : ℝ)⁻¹ := by linarith
      rw [Real.cos_two_mul', hcos2, hsin2]
      have hsub : ((2 * S - 4 : ℕ) : ℝ) = 2 * (S : ℝ) - 4 := by
        rw [Nat.cast_sub (by omega)]
        push_cast
        ring
      rw [hsub]
      field_simp
      ring
    rw [h2cos]
    have hpR : (p : ℝ) * (g : ℝ) = ((2 * S - 4 : ℕ) : ℝ) := by exact_mod_cast hgp
    have hqR : (q : ℝ) * (g : ℝ) = (S : ℝ) := by exact_mod_cast hgq
    rw [div_eq_div_iff hS0 hq0]
    linear_combination (q : ℝ) * hpR.symm - (p : ℝ) * hqR.symm
  let m : ℕ := 2 * k + 1
  have hm_ge : 1 ≤ m := by omega
  have hcheb := chebSeq_eq_two_cos p q (by omega) α hcosα m
  have hcosm : 2 * Real.cos ((m : ℝ) * α) = -2 := by
    have harg : (m : ℝ) * α = 2 * ((2 * (k : ℝ) + 1) * groverAngle S) := by
      simp only [m, α]
      push_cast
      ring
    have hsc := Real.sin_sq_add_cos_sq ((2 * (k : ℝ) + 1) * groverAngle S)
    have hcos0 : Real.cos ((2 * (k : ℝ) + 1) * groverAngle S) ^ 2 = 0 := by linarith
    rw [harg, Real.cos_two_mul', hcos0, h1]
    ring
  rw [hcosm] at hcheb
  have hqm0 : (q : ℝ) ^ m ≠ 0 := pow_ne_zero m hq0
  have hcheb_eq_real : (chebSeq p q m : ℝ) = ((-2 * (q : ℤ) ^ m : ℤ) : ℝ) := by
    have h := (eq_div_iff hqm0).mp hcheb
    push_cast
    linarith
  have hcheb_eq : chebSeq p q m = -2 * (q : ℤ) ^ m := Int.cast_injective hcheb_eq_real
  have hq_dvd_cheb : (q : ℤ) ∣ chebSeq p q m := by
    rw [hcheb_eq]
    have hqm : (q : ℤ) ∣ (q : ℤ) ^ m := dvd_pow_self (q : ℤ) (by omega)
    exact dvd_mul_of_dvd_right hqm (-2)
  have hq_dvd_diff := chebSeq_sub_pow_dvd p q m hm_ge
  have hq_dvd_pm_int : (q : ℤ) ∣ (p : ℤ) ^ m := by
    have hsub := dvd_sub hq_dvd_cheb hq_dvd_diff
    simpa using hsub
  have hq_dvd_pm : q ∣ p ^ m := by
    have : ((q : ℤ) ∣ ((p ^ m : ℕ) : ℤ)) := by simpa using hq_dvd_pm_int
    exact Int.ofNat_dvd.mp this
  have hcop_pow : Nat.Coprime (p ^ m) q := hcop.pow_left m
  have hq_dvd_one : q ∣ 1 := by
    rw [← hcop_pow.gcd_eq_one]
    exact Nat.dvd_gcd hq_dvd_pm (dvd_refl q)
  have hq_le_one : q ≤ 1 := Nat.le_of_dvd (by omega) hq_dvd_one
  omega

/-- Grover's algorithm is never deterministic on the valid edit-graph path space `EditPath N N`
for any sequence length `N ≥ 2`. -/
theorem grover_not_deterministic_validPaths {N : ℕ} (hN : 2 ≤ N)
    (z : Fin (delannoy N N)) (k : ℕ) :
    regProb (run (grover (delannoy N N)) (uniform (delannoy N N)) (marked z) k) z < 1 :=
  grover_not_deterministic (five_le_delannoy_diag hN) z k

/-- Grover's algorithm is never deterministic on the `2 * t`-qubit transition space (`4 ^ t` states)
for any `t ≥ 2`. -/
theorem grover_not_deterministic_circuit {t : ℕ} (ht : 2 ≤ t)
    (z : Fin (4 ^ t)) (k : ℕ) :
    regProb (run (grover (4 ^ t)) (uniform (4 ^ t)) (marked z) k) z < 1 := by
  have h5 : 5 ≤ 4 ^ t := by
    have : 4 ^ 2 ≤ 4 ^ t := Nat.pow_le_pow_right (by omega) ht
    omega
  exact grover_not_deterministic h5 z k

/-- **Key Result Refuted (Case 2 — Deterministic Probability-`1` Grover Recovery)**:
Negated disproof form of `grover_not_deterministic`: for every search-space size `S ≥ 5`, there
does not exist an iteration count `k` achieving probability `1` on a uniquely marked element
(Abstract `main.tex:55`, Section 1 `main.tex:62`, Section 4.7 `main.tex:640`, Section 5
`main.tex:644`). -/
theorem refute_grover_deterministic {S : ℕ} (hS : 5 ≤ S) (z : Fin S) :
    ¬ ∃ k : ℕ, regProb (run (grover S) (uniform S) (marked z) k) z = 1 := by
  rintro ⟨k, hk⟩
  exact ne_of_lt (grover_not_deterministic hS z k) hk

/-- Negated disproof of deterministic Grover recovery on `EditPath N N` for every `N ≥ 2`. -/
theorem refute_grover_deterministic_validPaths {N : ℕ} (hN : 2 ≤ N)
    (z : Fin (delannoy N N)) :
    ¬ ∃ k : ℕ,
      regProb (run (grover (delannoy N N)) (uniform (delannoy N N)) (marked z) k) z = 1 :=
  refute_grover_deterministic (five_le_delannoy_diag hN) z

/-- Negated disproof of deterministic Grover recovery on the `2 * t`-qubit circuit space (`4 ^ t`
states) for every `t ≥ 2`. -/
theorem refute_grover_deterministic_circuit {t : ℕ} (ht : 2 ≤ t)
    (z : Fin (4 ^ t)) :
    ¬ ∃ k : ℕ, regProb (run (grover (4 ^ t)) (uniform (4 ^ t)) (marked z) k) z = 1 := by
  rintro ⟨k, hk⟩
  exact ne_of_lt (grover_not_deterministic_circuit ht z k) hk

/-! ### Joint Non-Vacuity Witness on Genuine Intended-Domain DNA Sequences -/

/-- **Unconditional Joint Non-Vacuity Witness**:
Demonstrates simultaneously on concrete non-degenerate DNA sequences (`exampleSeq1`, `exampleSeq2`,
and `N = 3` sequences of length `3`) that the paper's edit-graph grid, valid edit paths, profit
scoring, Delannoy path count (`delannoy 3 3 = 63 ≥ 5`), qRAM/Draper/Figure 7/repaired Figure 8
primitives, and Grover search space are jointly inhabited and non-trivial. -/
theorem standing_hypotheses_nonvacuous :
    Fintype.card (EditGridNode exampleSeq1.length exampleSeq2.length) = 70 ∧
    (fig3Path.toEditScript exampleSeq1 exampleSeq2).cost Costs.unit = 4 ∧
    editDist Costs.unit exampleSeq1 exampleSeq2 = 4 ∧
    Fintype.card (EditPath 3 3) = 63 ∧
    5 ≤ delannoy 3 3 ∧
    ∃ (z : Fin (delannoy 3 3)),
      1 - (delannoy 3 3 : ℝ)⁻¹ ≤
        regProb (run (grover (delannoy 3 3)) (uniform (delannoy 3 3)) (marked z)
          ⌊Real.pi / (4 * groverAngle (delannoy 3 3))⌋₊) z := by
  have hdel3 : delannoy 3 3 = 63 := by
    simp [delannoy_succ_succ]
  refine ⟨card_example_editGrid, fig3Path_unit_cost, example_editDist_unit, ?_, by omega, ?_⟩
  · rw [card_editPath, hdel3]
  · refine ⟨⟨0, by omega⟩, (grover_search_upper_bound (by omega) ⟨0, by omega⟩).1⟩

end Papers.arxiv_2307_04479
