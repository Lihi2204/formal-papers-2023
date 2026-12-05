module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meyer Scetbon, "Polynomial-Time Solvers for
   the Discrete $\infty$-Optimal Transport Problems", arXiv:2304.13467 (v1),
   https://arxiv.org/abs/2304.13467v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Optimization.HopcroftKarp.Solver
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2304_13467.Defs

import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial-Time Solver for the Discrete Monge $\infty$-Optimal Transport Problem

Formalizes Section 2 of Meyer Scetbon (2023), giving the polynomial-time threshold-and-matching
algorithm (`mongeInfOTSolver`) for the discrete Monge $\infty$-optimal transport problem
$\min_{\sigma \in \mathcal{S}_n} \max_{1 \le i \le n} C_{i, \sigma(i)}$ over uniform finitely
supported probability measures of size $n$:

1. **Permutation support decision and permanent positivity**: `checkPermSupport`, equivalence
   between positivity of the matrix permanent of `Matrix.of (prefixSupport pairs k)` and
   `SimpleGraph.checkPerm` (`permanent_prefixSupport_pos_iff`), and full-grid termination at
   $k = n^2$ (`permanent_prefixSupport_all_pos`).
2. **Constructive Monge $\infty$-OT solver**: `MongeSolverResult`, `mongeInfOTSolverAux`, and
   `mongeInfOTSolver`, sorting `C` via `argsortMatrix` and scanning non-decreasing prefixes until a
   permutation appears in `P_temp`.
3. **Termination, optimality, and measure-theoretic bridges**: stopping-step bounds
   $1 \le k \le n^2$ (`mongeInfOTSolver_step_bounds`), lower bound via support-inclusion
   contradiction at step $k - 1$ (`mongeInfOTSolver_lower_bound`), extracted permutation support and
   bottleneck attainment (`mongeInfOTSolver_perm_mem`), exact optimality
   (`mongeInfOTSolver_correct`), and bridges to `MongeOTInf` and `OTInf`
   (`mongeOTInf_eq_mongeInfOTSolver`, `otInf_uniform_eq_mongeInfOTSolver`).
4. **Polynomial time and memory complexity**: explicit $O(n^{4.5})$ algebraic operation bounds in
   `ℕ` (`mongeInfOTSolver_ops_le_nat`) and `ℝ` (`mongeInfOTSolver_ops_le_real`), quadratic $O(n^2)$
   memory size (`mongeInfOTSolver_mem_cells_eq`), and concrete non-diagonal $2 \times 2$ and
   $3 \times 3$ examples where greedy row-minima collide.

## Main declarations

- `Papers.arxiv_2304_13467.checkPermSupport`, `exists_prod_prefixSupport_pos_iff`,
  `permanent_prefixSupport_pos_iff`, `permanent_prefixSupport_all_pos`.
- `Papers.arxiv_2304_13467.MongeSolverResult`, `mongeInfOTSolverAux`, `mongeInfOTSolver`.
- `Papers.arxiv_2304_13467.mongeInfOTSolver_step_bounds`, `mongeInfOTSolver_lower_bound`,
  `mongeInfOTSolver_perm_mem`, `mongeInfOTSolver_correct`, `mongeOTInf_eq_mongeInfOTSolver`,
  `otInf_uniform_eq_mongeInfOTSolver`.
- `Papers.arxiv_2304_13467.mongeInfOTSolver_ops_le_nat`, `mongeInfOTSolver_ops_le_real`,
  `mongeInfOTSolver_mem_cells_eq`.
- `Papers.arxiv_2304_13467.bottleneckExample2`, `mongeInfOTSolver_bottleneckExample2`,
  `bottleneckExample3`, `mongeInfOTSolver_bottleneckExample3`.

## Source correspondence

- `neurips_2023.tex` (`arXiv:2304.13467v1`), Section 2, eq. , Algorithm 1, correctness
  proof (lines 140–157), and complexity analysis (line 159).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2304_13467

open MeasureTheory
open scoped ENNReal

/-! ### 1. Permutation Support Decision and Matrix Permanent Positivity -/

section PermanentBridge

/-- Constructive permutation support checker deciding via Hopcroft–Karp maximum bipartite matching
whether the edge list `edges` on `Fin n × Fin n` contains the graph of a permutation in
`Equiv.Perm (Fin n)`, returning `(ok, permOpt, ops)`. -/
def checkPermSupport (n : ℕ) (edges : List (Fin n × Fin n)) :
    Bool × Option (Equiv.Perm (Fin n)) × ℕ :=
  SimpleGraph.checkPerm n edges

/-- Definitional unfolding of `checkPermSupport` in terms of `SimpleGraph.checkPerm`. -/
theorem checkPermSupport_def (n : ℕ) (edges : List (Fin n × Fin n)) :
    checkPermSupport n edges = SimpleGraph.checkPerm n edges := rfl

/-- Existence of a permutation `σ` with `∏ i, prefixSupport pairs k i (σ i) > 0` is equivalent to
`SimpleGraph.checkPerm` returning `true` on `pairs.take k`. -/
theorem exists_prod_prefixSupport_pos_iff {n : ℕ} (pairs : List (Fin n × Fin n)) (k : ℕ) :
    (∃ σ : Equiv.Perm (Fin n), 0 < ∏ i : Fin n, prefixSupport pairs k i (σ i)) ↔
      (SimpleGraph.checkPerm n (pairs.take k)).1 = true := by
  rw [(SimpleGraph.checkPerm_spec n (pairs.take k)).1]
  refine exists_congr fun σ ↦ ⟨fun hpos i ↦ ?_, fun hall ↦
    Finset.prod_pos fun i _ ↦ (prefixSupport_pos_iff pairs k i (σ i)).mpr (hall i)⟩
  by_contra hnot
  exact hpos.ne' (Finset.prod_eq_zero (Finset.mem_univ i)
    ((prefixSupport_eq_zero_iff pairs k i (σ i)).mpr hnot))

/-- Positivity of the matrix permanent of `P_temp := Matrix.of (prefixSupport pairs k)` is
equivalent to `SimpleGraph.checkPerm` returning `true` on the prefix `pairs.take k`. -/
theorem permanent_prefixSupport_pos_iff {n : ℕ} (pairs : List (Fin n × Fin n)) (k : ℕ) :
    0 < (Matrix.of (prefixSupport pairs k)).permanent ↔
      (SimpleGraph.checkPerm n (pairs.take k)).1 = true := by
  refine SimpleGraph.permanent_pos_iff_checkPerm (pairs.take k)
    (Matrix.of (prefixSupport pairs k)) (fun i j ↦ prefixSupport_nonneg pairs k i j) fun i j ↦ ?_
  simp [Matrix.of_apply, prefixSupport_pos_iff]

/-- At full prefix length `k = n * n` for `pairs := (argsortMatrix C).1`, the temporary indicator
matrix `Matrix.of (prefixSupport pairs (n * n))` equals the all-ones matrix, has permanent at least
`1` (hence strictly positive), and satisfies `(SimpleGraph.checkPerm n (pairs.take (n * n))).1 =
true`. -/
theorem permanent_prefixSupport_all_pos {n : ℕ} (C : Fin n → Fin n → ℝ) :
    let pairs := (argsortMatrix C).1
    let P_temp := Matrix.of (prefixSupport pairs (n * n))
    P_temp = Matrix.of (fun _ _ ↦ (1 : ℝ)) ∧ 1 ≤ P_temp.permanent ∧ 0 < P_temp.permanent ∧
      (SimpleGraph.checkPerm n (pairs.take (n * n))).1 = true := by
  dsimp only
  have hmat : Matrix.of (prefixSupport (argsortMatrix C).1 (n * n)) =
      Matrix.of (fun _ _ ↦ (1 : ℝ)) := by
    ext i j; simp only [Matrix.of_apply]
    have hmem : (i, j) ∈ (argsortMatrix C).1.take (n * n) := by
      rw [List.take_of_length_le (argsortMatrix_length C).le]; exact mem_argsortMatrix C (i, j)
    change (if (i, j) ∈ (argsortMatrix C).1.take (n * n) then (1 : ℝ) else 0) = 1
    split_ifs; rfl
  have hperm_one : 1 ≤ (Matrix.of (fun _ _ : Fin n ↦ (1 : ℝ))).permanent := by
    have hval : (Matrix.of (fun _ _ : Fin n ↦ (1 : ℝ))).permanent = (Nat.factorial n : ℝ) := by
      simp [Matrix.permanent, Fintype.card_perm]
    rw [hval]; exact_mod_cast Nat.factorial_pos n
  have hge1 : 1 ≤ (Matrix.of (prefixSupport (argsortMatrix C).1 (n * n))).permanent :=
    hmat ▸ hperm_one
  have hpos : 0 < (Matrix.of (prefixSupport (argsortMatrix C).1 (n * n))).permanent :=
    zero_lt_one.trans_le hge1
  exact ⟨hmat, hge1, hpos, (permanent_prefixSupport_pos_iff (argsortMatrix C).1 (n * n)).mp hpos⟩

end PermanentBridge

/-! ### 2. Constructive Monge $\infty$-Optimal Transport Solver -/

section Algorithm

/-- Output record of the constructive discrete Monge $\infty$-optimal transport solver
`mongeInfOTSolver`, bundling the optimal bottleneck value, an optimal permutation attaining it, the
stopping iteration `step`, and the cumulative algebraic operation count `ops`. -/
@[ext]
structure MongeSolverResult (n : ℕ) where
  /-- Returned bottleneck cost `C[I[k], J[k]]` at stopping iteration `k = step`. -/
  val : ℝ
  /-- Permutation in `Equiv.Perm (Fin n)` extracted from the maximum matching at stopping step `k`.
  -/
  perm : Equiv.Perm (Fin n)
  /-- 1-indexed stopping step `k` at which the prefix indicator matrix first supports a permutation.
  -/
  step : ℕ
  /-- Cumulative count of comparisons and graph matching operations executed by the solver. -/
  ops : ℕ

/-- Auxiliary `while`-loop runner for `mongeInfOTSolver`: given sorted index pairs `pairs`, current
prefix length `k`, and operation accumulator `ops`, queries `checkPermSupport n (pairs.take k)` and
either returns the bottleneck entry at `k - 1` with the extracted permutation or increments
`k ← k + 1` while `k < pairs.length`. -/
def mongeInfOTSolverAux {n : ℕ} [NeZero n] (C : Fin n → Fin n → ℝ)
    (pairs : List (Fin n × Fin n)) (k ops : ℕ) : MongeSolverResult n :=
  let chk := checkPermSupport n (pairs.take k)
  let zeroIdx : Fin n := ⟨0, NeZero.pos n⟩
  match chk.2.1 with
  | some σ =>
      if hk : 0 < k ∧ k - 1 < pairs.length then
        let cell := pairs[k - 1]'hk.2
        { val := C cell.1 cell.2, perm := σ, step := k, ops := ops + chk.2.2 }
      else
        { val := C zeroIdx zeroIdx, perm := σ, step := k, ops := ops + chk.2.2 }
  | none =>
      if _ : k < pairs.length then
        mongeInfOTSolverAux C pairs (k + 1) (ops + chk.2.2 + 1)
      else
        { val := C zeroIdx zeroIdx, perm := Equiv.refl (Fin n), step := k, ops := ops + chk.2.2 }
termination_by pairs.length - k
decreasing_by omega

/-- Polynomial-time solver for the discrete Monge $\infty$-optimal transport problem: sorts `C` in
non-decreasing order via `argsortMatrix C`, starts at empty support `k = 0`, and adds sorted cells
one by one until `checkPermSupport` extracts a permutation supported on the first `k` cells. -/
noncomputable def mongeInfOTSolver {n : ℕ} [NeZero n] (C : Fin n → Fin n → ℝ) :
    MongeSolverResult n :=
  let sorted := argsortMatrix C
  mongeInfOTSolverAux C sorted.1 0 sorted.2

/-- Definitional unfolding of `mongeInfOTSolver`. -/
theorem mongeInfOTSolver_def {n : ℕ} [NeZero n] (C : Fin n → Fin n → ℝ) :
    mongeInfOTSolver C = mongeInfOTSolverAux C (argsortMatrix C).1 0 (argsortMatrix C).2 := rfl

private lemma mongeInfOTSolverAux_spec {n : ℕ} [NeZero n] (C : Fin n → Fin n → ℝ)
    (pairs : List (Fin n × Fin n))
    (hend : (SimpleGraph.checkPerm n (pairs.take pairs.length)).1 = true)
    (k ops : ℕ) (hk_le : k ≤ pairs.length) :
    let res := mongeInfOTSolverAux C pairs k ops
    k ≤ res.step ∧ res.step ≤ pairs.length ∧
      (SimpleGraph.checkPerm n (pairs.take res.step)).1 = true ∧
      (∀ j, k ≤ j → j < res.step → (SimpleGraph.checkPerm n (pairs.take j)).1 = false) ∧
      (∀ i : Fin n, (i, res.perm i) ∈ pairs.take res.step) ∧
      (0 < res.step → ∀ hlt : res.step - 1 < pairs.length,
        res.val = C (pairs[res.step - 1]'hlt).1 (pairs[res.step - 1]'hlt).2) := by
  rw [mongeInfOTSolverAux]
  dsimp only [checkPermSupport_def]
  have hspec := SimpleGraph.checkPerm_spec n (pairs.take k)
  cases hbool : (SimpleGraph.checkPerm n (pairs.take k)).1 with
  | true =>
    obtain ⟨σ, hsome, hmem⟩ := hspec.2.1 hbool
    rw [hsome]; dsimp only
    split_ifs with hk
    · exact ⟨le_rfl, hk_le, hbool, fun _ hkj hjk ↦ absurd hjk (not_lt_of_ge hkj), hmem,
        fun _ _ ↦ rfl⟩
    · exact ⟨le_rfl, hk_le, hbool, fun _ hkj hjk ↦ absurd hjk (not_lt_of_ge hkj), hmem,
        fun hpos hlt ↦ (hk ⟨hpos, hlt⟩).elim⟩
  | false =>
    rw [hspec.2.2 hbool]; dsimp only
    have hlt_len : k < pairs.length := by
      rcases Nat.eq_or_lt_of_le hk_le with rfl | hlt
      · rw [hend] at hbool; cases hbool
      · exact hlt
    split_ifs
    obtain ⟨ih1, ih2, ih3, ih4, ih5, ih6⟩ := mongeInfOTSolverAux_spec C pairs hend (k + 1)
      (ops + (SimpleGraph.checkPerm n (pairs.take k)).2.2 + 1) (by omega)
    refine ⟨by omega, ih2, ih3, fun j hkj hjs ↦ ?_, ih5, ih6⟩
    rcases Nat.eq_or_lt_of_le hkj with rfl | hgt
    · exact hbool
    · exact ih4 j (by omega) hjs
termination_by pairs.length - k
decreasing_by omega

private lemma mongeInfOTSolver_core_spec {n : ℕ} [NeZero n] (C : Fin n → Fin n → ℝ) :
    let pairs := (argsortMatrix C).1
    let res := mongeInfOTSolver C
    (1 ≤ res.step ∧ res.step ≤ n * n) ∧
      (SimpleGraph.checkPerm n (pairs.take res.step)).1 = true ∧
      (∀ j < res.step, (SimpleGraph.checkPerm n (pairs.take j)).1 = false) ∧
      (∀ i : Fin n, (i, res.perm i) ∈ pairs.take res.step) ∧
      (∀ hlt : res.step - 1 < pairs.length,
        res.val = C (pairs[res.step - 1]'hlt).1 (pairs[res.step - 1]'hlt).2) := by
  dsimp only [mongeInfOTSolver_def]
  set pairs := (argsortMatrix C).1
  have hlen : pairs.length = n * n := argsortMatrix_length C
  have hend : (SimpleGraph.checkPerm n (pairs.take pairs.length)).1 = true :=
    hlen ▸ (permanent_prefixSupport_all_pos C).2.2.2
  obtain ⟨_, hle, htrue, hfalse, hmem, hval⟩ :=
    mongeInfOTSolverAux_spec C pairs hend 0 (argsortMatrix C).2 (Nat.zero_le _)
  have hzero_false : (SimpleGraph.checkPerm n (pairs.take 0)).1 = false := by
    simp [SimpleGraph.checkPerm_nil (NeZero.pos n)]
  have hstep_pos : 1 ≤ (mongeInfOTSolverAux C pairs 0 (argsortMatrix C).2).step := by
    by_contra hnot
    rw [show (mongeInfOTSolverAux C pairs 0 (argsortMatrix C).2).step = 0 by omega,
      hzero_false] at htrue
    cases htrue
  exact ⟨⟨hstep_pos, hle.trans_eq hlen⟩, htrue, fun j hj ↦ hfalse j (Nat.zero_le j) hj, hmem,
    fun hlt ↦ hval hstep_pos hlt⟩

end Algorithm

/-! ### 3. Termination, Correctness, Optimality, and Continuous Bridges -/

section Correctness

/-- The stopping iteration `(mongeInfOTSolver C).step` satisfies `1 ≤ step ≤ n * n`. -/
theorem mongeInfOTSolver_step_bounds {n : ℕ} [NeZero n] (C : Fin n → Fin n → ℝ) :
    1 ≤ (mongeInfOTSolver C).step ∧ (mongeInfOTSolver C).step ≤ n * n :=
  (mongeInfOTSolver_core_spec C).1

/-- The 0-indexed stopping cell `(mongeInfOTSolver C).step - 1` lies strictly within
`(argsortMatrix C).1.length`. -/
theorem mongeInfOTSolver_sub_one_lt_length {n : ℕ} [NeZero n] (C : Fin n → Fin n → ℝ) :
    (mongeInfOTSolver C).step - 1 < (argsortMatrix C).1.length := by
  obtain ⟨h1, h2⟩ := mongeInfOTSolver_step_bounds C
  rw [argsortMatrix_length]; omega

/-- The value returned by `mongeInfOTSolver C` is the cost matrix entry at index
`(mongeInfOTSolver C).step - 1` of `(argsortMatrix C).1`. -/
theorem mongeInfOTSolver_val_eq {n : ℕ} [NeZero n] (C : Fin n → Fin n → ℝ) :
    let cell :=
      (argsortMatrix C).1[(mongeInfOTSolver C).step - 1]'(mongeInfOTSolver_sub_one_lt_length C)
    (mongeInfOTSolver C).val = C cell.1 cell.2 :=
  (mongeInfOTSolver_core_spec C).2.2.2.2 (mongeInfOTSolver_sub_one_lt_length C)

/-- Lower bound for `mongeInfOTSolver`: for every permutation `σ : Equiv.Perm (Fin n)`, the returned
value `(mongeInfOTSolver C).val` is at most `mongeDiscreteObj C σ`, because strict sub-optimality
would force the graph of `σ` into `(argsortMatrix C).1.take (step - 1)` where no permutation exists.
-/
theorem mongeInfOTSolver_lower_bound {n : ℕ} [NeZero n] (C : Fin n → Fin n → ℝ)
    (σ : Equiv.Perm (Fin n)) :
    (mongeInfOTSolver C).val ≤ mongeDiscreteObj C σ := by
  by_contra hlt; push Not at hlt
  obtain ⟨⟨h1, _⟩, _, hfalse, _, _⟩ := mongeInfOTSolver_core_spec C
  set pairs := (argsortMatrix C).1
  set k := (mongeInfOTSolver C).step
  have hk_lt : k - 1 < pairs.length := mongeInfOTSolver_sub_one_lt_length C
  have hval : (mongeInfOTSolver C).val = C (pairs[k - 1]'hk_lt).1 (pairs[k - 1]'hk_lt).2 :=
    mongeInfOTSolver_val_eq C
  have hsupp : ∀ i : Fin n, (i, σ i) ∈ pairs.take (k - 1) := fun i ↦ by
    have hi_lt : C i (σ i) < C (pairs[k - 1]'hk_lt).1 (pairs[k - 1]'hk_lt).2 :=
      (MeasureTheory.le_mongeSupCost C σ i).trans_lt (hval ▸ hlt)
    obtain ⟨j, hj, hij⟩ := List.mem_iff_getElem.mp (mem_argsortMatrix C (i, σ i))
    have hj_lt : j < k - 1 := by
      by_contra hge
      have hmono := argsortMatrix_mono C (Nat.le_of_not_lt hge) hj
      have heq_cost : C (pairs[j]'hj).1 (pairs[j]'hj).2 = C i (σ i) := by
        change C (pairs[j]'hj).1 (pairs[j]'hj).2 = C (i, σ i).1 (i, σ i).2; rw [hij]
      linarith
    exact List.mem_take_iff_getElem.mpr ⟨j, by omega, hij⟩
  have hchk_true : (SimpleGraph.checkPerm n (pairs.take (k - 1))).1 = true :=
    (SimpleGraph.checkPerm_spec n (pairs.take (k - 1))).1.mpr ⟨σ, hsupp⟩
  have hchk_false := hfalse (k - 1) (by omega)
  rw [hchk_true] at hchk_false; cases hchk_false

/-- Support and bottleneck attainment for the permutation `(mongeInfOTSolver C).perm`: its graph is
contained in the first `step` sorted pairs, contains the critical pair at `step - 1`, and has
discrete Monge objective equal to `(mongeInfOTSolver C).val`. -/
theorem mongeInfOTSolver_perm_mem {n : ℕ} [NeZero n] (C : Fin n → Fin n → ℝ) :
    (∀ i, (i, (mongeInfOTSolver C).perm i) ∈
        (argsortMatrix C).1.take (mongeInfOTSolver C).step) ∧
      (∃ i₀, (i₀, (mongeInfOTSolver C).perm i₀) =
        (argsortMatrix C).1[(mongeInfOTSolver C).step - 1]'(mongeInfOTSolver_sub_one_lt_length C)) ∧
      mongeDiscreteObj C (mongeInfOTSolver C).perm = (mongeInfOTSolver C).val := by
  obtain ⟨⟨h1, _⟩, _, hfalse, hmem, _⟩ := mongeInfOTSolver_core_spec C
  set pairs := (argsortMatrix C).1
  set res := mongeInfOTSolver C
  have hk_lt : res.step - 1 < pairs.length := mongeInfOTSolver_sub_one_lt_length C
  have hval : res.val = C (pairs[res.step - 1]'hk_lt).1 (pairs[res.step - 1]'hk_lt).2 :=
    mongeInfOTSolver_val_eq C
  have hex_crit : ∃ i₀ : Fin n, (i₀, res.perm i₀) = pairs[res.step - 1]'hk_lt := by
    by_contra hno; push Not at hno
    have hmem_pred : ∀ i : Fin n, (i, res.perm i) ∈ pairs.take (res.step - 1) := fun i ↦ by
      obtain ⟨j, hj, hij⟩ := List.mem_take_iff_getElem.mp (hmem i)
      have hj_lt_step : j < res.step := lt_of_lt_of_le hj (Nat.min_le_left _ _)
      have hj_ne : j ≠ res.step - 1 := by rintro rfl; exact hno i hij.symm
      exact List.mem_take_iff_getElem.mpr ⟨j, by omega, hij⟩
    have hchk_true : (SimpleGraph.checkPerm n (pairs.take (res.step - 1))).1 = true :=
      (SimpleGraph.checkPerm_spec n (pairs.take (res.step - 1))).1.mpr ⟨res.perm, hmem_pred⟩
    have hchk_false := hfalse (res.step - 1) (by omega)
    rw [hchk_true] at hchk_false; cases hchk_false
  have hobj_le : mongeDiscreteObj C res.perm ≤ res.val := by
    rw [hval]
    refine MeasureTheory.mongeSupCost_le_iff.mpr fun i ↦ ?_
    obtain ⟨j, hj, hij⟩ := List.mem_take_iff_getElem.mp (hmem i)
    have hj_lt : j < res.step := lt_of_lt_of_le hj (Nat.min_le_left _ _)
    have hmono := argsortMatrix_mono C (show j ≤ res.step - 1 by omega) hk_lt
    have heq_cost : C (pairs[j]'(by omega)).1 (pairs[j]'(by omega)).2 = C i (res.perm i) := by
      change C (pairs[j]'(by omega)).1 (pairs[j]'(by omega)).2 =
        C (i, res.perm i).1 (i, res.perm i).2
      rw [hij]
    linarith
  have hobj_ge : res.val ≤ mongeDiscreteObj C res.perm := by
    obtain ⟨i₀, hi₀⟩ := hex_crit; rw [hval, ← hi₀]
    exact MeasureTheory.le_mongeSupCost C res.perm i₀
  exact ⟨hmem, hex_crit, le_antisymm hobj_le hobj_ge⟩

/-- Exact optimality of `mongeInfOTSolver`: the returned value equals `mongeDiscreteOpt C`, and the
extracted permutation `(mongeInfOTSolver C).perm` attains `mongeDiscreteOpt C`. -/
theorem mongeInfOTSolver_correct {n : ℕ} [NeZero n] (C : Fin n → Fin n → ℝ) :
    (mongeInfOTSolver C).val = mongeDiscreteOpt C ∧
      mongeDiscreteObj C (mongeInfOTSolver C).perm = mongeDiscreteOpt C := by
  have hlb : (mongeInfOTSolver C).val ≤ mongeDiscreteOpt C :=
    MeasureTheory.le_minMongeSupCost (mongeInfOTSolver_lower_bound C)
  have hperm_eq := (mongeInfOTSolver_perm_mem C).2.2
  have hub : mongeDiscreteOpt C ≤ (mongeInfOTSolver C).val :=
    (MeasureTheory.minMongeSupCost_le C (mongeInfOTSolver C).perm).trans_eq hperm_eq
  have hval_eq : (mongeInfOTSolver C).val = mongeDiscreteOpt C := le_antisymm hlb hub
  exact ⟨hval_eq, hperm_eq.trans hval_eq⟩

/-- Exact bridge from continuous `MongeOTInf` on uniform discrete measures with injective source
points `x` to the output of `mongeInfOTSolver`. -/
theorem mongeOTInf_eq_mongeInfOTSolver {X Y : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {n : ℕ} [NeZero n] {x : Fin n → X} (hx : Function.Injective x) (y : Fin n → Y)
    (c : X × Y → ℝ) :
    MongeOTInf (costENN c) (uniformMeasure x) (uniformMeasure y) =
      ENNReal.ofReal (mongeInfOTSolver (costMatrix c x y)).val := by
  rw [mongeOTInf_uniformMeasure_eq hx y c, (mongeInfOTSolver_correct (costMatrix c x y)).1]

/-- Exact bridge from continuous Kantorovich `OTInf` on uniform discrete measures with injective
source points `x` and nonnegative cost `c` to the output of `mongeInfOTSolver`. -/
theorem otInf_uniform_eq_mongeInfOTSolver {X Y : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {n : ℕ} [NeZero n] {x : Fin n → X} (hx : Function.Injective x) (y : Fin n → Y)
    {c : X × Y → ℝ} (hc : ∀ i j, 0 ≤ c (x i, y j)) :
    OTInf (costENN c) (uniformMeasure x) (uniformMeasure y) =
      ENNReal.ofReal (mongeInfOTSolver (costMatrix c x y)).val := by
  rw [otInf_uniformMeasure_eq_mongeOTInf hx y hc, mongeOTInf_eq_mongeInfOTSolver hx y c]

end Correctness

/-! ### 4. Polynomial Time $O(n^{4.5})$ and Quadratic Space $O(n^2)$ Complexity -/

section Complexity

/-- Explicit `O(n^2 log n)` comparison bound for sorting an `n × n` matrix via `argsortMatrix`. -/
theorem argsortMatrix_ops_square_le {n : ℕ} (C : Fin n → Fin n → ℝ) :
    (argsortMatrix C).2 ≤ n ^ 2 + 4 * n ^ 2 * Nat.clog 2 n := by
  have hbase := argsortMatrix_ops_le C
  have hclog_sq : Nat.clog 2 (n * n) ≤ 2 * Nat.clog 2 n := by
    have hn_pow : n ≤ 2 ^ Nat.clog 2 n := (Nat.clog_le_iff_le_pow (by decide)).mp le_rfl
    refine Nat.clog_le_of_le_pow ?_
    calc n * n ≤ 2 ^ Nat.clog 2 n * 2 ^ Nat.clog 2 n := Nat.mul_le_mul hn_pow hn_pow
      _ = 2 ^ (2 * Nat.clog 2 n) := by rw [two_mul, pow_add]
  have hmul : 2 * (n * n) * Nat.clog 2 (n * n) ≤ 4 * n ^ 2 * Nat.clog 2 n := by
    calc 2 * (n * n) * Nat.clog 2 (n * n)
        ≤ 2 * (n * n) * (2 * Nat.clog 2 n) := Nat.mul_le_mul_left _ hclog_sq
      _ = 4 * n ^ 2 * Nat.clog 2 n := by ring
  have hsq : n * n = n ^ 2 := (sq n).symm
  omega

private lemma mongeInfOTSolverAux_ops_le {n : ℕ} [NeZero n] (C : Fin n → Fin n → ℝ)
    (pairs : List (Fin n × Fin n)) (k ops : ℕ) (hk_le : k ≤ pairs.length) :
    let M := pairs.length
    (mongeInfOTSolverAux C pairs k ops).ops ≤
      ops + (24 * (M + 1) * (M + 2) - 24 * k * (k + 1)) * (Nat.sqrt n + 1) + (M - k) := by
  dsimp only
  set M := pairs.length
  set s := Nat.sqrt n
  have hchk_le : (checkPermSupport n (pairs.take k)).2.2 ≤ 48 * (k + 1) * (s + 1) := by
    rw [checkPermSupport_def]
    have h1 := SimpleGraph.checkPerm_ops_le n (pairs.take k)
    have h2 : (pairs.take k).length ≤ k := List.length_take_le k pairs
    exact h1.trans (Nat.mul_le_mul_right (s + 1) (by omega))
  have hstep_poly : 24 * k * (k + 1) + 48 * (k + 1) ≤ 24 * (M + 1) * (M + 2) := by
    rw [show 24 * k * (k + 1) + 48 * (k + 1) = 24 * (k + 1) * (k + 2) by ring]
    exact Nat.mul_le_mul (by omega) (by omega)
  have hsingle : (checkPermSupport n (pairs.take k)).2.2 ≤
      (24 * (M + 1) * (M + 2) - 24 * k * (k + 1)) * (s + 1) :=
    hchk_le.trans (Nat.mul_le_mul_right (s + 1) (by omega))
  rw [mongeInfOTSolverAux]; dsimp only
  cases hopt : (checkPermSupport n (pairs.take k)).2.1 with
  | some σ => dsimp only; split_ifs <;> dsimp only <;> omega
  | none =>
    dsimp only
    split_ifs with hlt
    · have ih := mongeInfOTSolverAux_ops_le C pairs (k + 1)
        (ops + (checkPermSupport n (pairs.take k)).2.2 + 1) (by omega)
      dsimp only at ih
      have htel : 48 * (k + 1) + (24 * (M + 1) * (M + 2) - 24 * (k + 1) * (k + 2)) =
          24 * (M + 1) * (M + 2) - 24 * k * (k + 1) := by
        have hk2 : 24 * (k + 1) * (k + 2) = 24 * k * (k + 1) + 48 * (k + 1) := by ring
        omega
      calc (mongeInfOTSolverAux C pairs (k + 1)
            (ops + (checkPermSupport n (pairs.take k)).2.2 + 1)).ops
          ≤ ops + (checkPermSupport n (pairs.take k)).2.2 + 1 +
              (24 * (M + 1) * (M + 2) - 24 * (k + 1) * (k + 2)) * (s + 1) + (M - (k + 1)) := ih
        _ ≤ ops + 48 * (k + 1) * (s + 1) + 1 +
              (24 * (M + 1) * (M + 2) - 24 * (k + 1) * (k + 2)) * (s + 1) + (M - (k + 1)) := by
            omega
        _ = ops + (48 * (k + 1) + (24 * (M + 1) * (M + 2) - 24 * (k + 1) * (k + 2))) * (s + 1) +
              (1 + (M - (k + 1))) := by ring
        _ = ops + (24 * (M + 1) * (M + 2) - 24 * k * (k + 1)) * (s + 1) + (M - k) := by
            rw [htel, show 1 + (M - (k + 1)) = M - k by omega]
    · dsimp only; omega
termination_by pairs.length - k
decreasing_by omega

/-- Explicit `ℕ`-valued algebraic operation bound for `mongeInfOTSolver`: at most
`128 * n ^ 4 * (Nat.sqrt n + 1)` total operations across `argsortMatrix` and the Hopcroft–Karp
permutation checks. -/
theorem mongeInfOTSolver_ops_le_nat {n : ℕ} [NeZero n] (C : Fin n → Fin n → ℝ) :
    (mongeInfOTSolver C).ops ≤ 128 * n ^ 4 * (Nat.sqrt n + 1) := by
  have hn1 : 1 ≤ n := NeZero.one_le
  have hn2 : 1 ≤ n ^ 2 := by nlinarith
  have hn4 : 1 ≤ n ^ 4 := by nlinarith
  have hn2_le : n ^ 2 ≤ n ^ 4 := by nlinarith
  set pairs := (argsortMatrix C).1
  set ops0 := (argsortMatrix C).2
  set s := Nat.sqrt n
  have hlen : pairs.length = n ^ 2 := (argsortMatrix_length C).trans (sq n).symm
  have hsort : ops0 ≤ 5 * n ^ 4 := by
    have hs1 := argsortMatrix_ops_square_le C
    have hclog_le : Nat.clog 2 n ≤ n := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
    have hmul : 4 * n ^ 2 * Nat.clog 2 n ≤ 4 * n ^ 2 * n := Nat.mul_le_mul_left _ hclog_le
    nlinarith
  rw [mongeInfOTSolver_def, mongeInfOTSolverAux]
  have hnil : checkPermSupport n (pairs.take 0) = (false, none, 1) := by
    simp [checkPermSupport_def, SimpleGraph.checkPerm_nil (NeZero.pos n)]
  dsimp only; rw [hnil]; dsimp only
  have h0lt : 0 < (argsortMatrix C).1.length := by rw [argsortMatrix_length]; nlinarith
  split_ifs
  have haux := mongeInfOTSolverAux_ops_le C pairs 1 (ops0 + 1 + 1) (by omega)
  dsimp only at haux; rw [hlen] at haux
  have hpoly : 24 * (n ^ 2 + 1) * (n ^ 2 + 2) - 24 * 1 * (1 + 1) ≤ 96 * n ^ 4 := by
    have hexp : 24 * (n ^ 2 + 1) * (n ^ 2 + 2) = 24 * n ^ 4 + 72 * n ^ 2 + 48 := by ring
    omega
  have hpoly_mul :
      (24 * (n ^ 2 + 1) * (n ^ 2 + 2) - 24 * 1 * (1 + 1)) * (s + 1) ≤ 96 * n ^ 4 * (s + 1) :=
    Nat.mul_le_mul_right (s + 1) hpoly
  have hrem : ops0 + 1 + 1 + (n ^ 2 - 1) ≤ 8 * n ^ 4 * (s + 1) :=
    (show ops0 + 1 + 1 + (n ^ 2 - 1) ≤ 8 * n ^ 4 * 1 by omega).trans
      (Nat.mul_le_mul_left _ (Nat.succ_pos s))
  calc (mongeInfOTSolverAux C pairs 1 (ops0 + 1 + 1)).ops
      ≤ ops0 + 1 + 1 + (24 * (n ^ 2 + 1) * (n ^ 2 + 2) - 24 * 1 * (1 + 1)) * (s + 1) +
          (n ^ 2 - 1) := haux
    _ ≤ 96 * n ^ 4 * (s + 1) + 8 * n ^ 4 * (s + 1) := by omega
    _ = 104 * n ^ 4 * (s + 1) := by ring
    _ ≤ 128 * n ^ 4 * (s + 1) := by nlinarith

/-- Real-valued $O(n^{4.5})$ algebraic operation bound for `mongeInfOTSolver`: at most
`256 * (n : ℝ) ^ (9 / 2 : ℝ)` operations. -/
theorem mongeInfOTSolver_ops_le_real {n : ℕ} [NeZero n] (C : Fin n → Fin n → ℝ) :
    ((mongeInfOTSolver C).ops : ℝ) ≤ 256 * (n : ℝ) ^ (9 / 2 : ℝ) := by
  have hnat : ((mongeInfOTSolver C).ops : ℝ) ≤
      128 * (n : ℝ) ^ 4 * ((Nat.sqrt n : ℝ) + 1) := by exact_mod_cast mongeInfOTSolver_ops_le_nat C
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast NeZero.one_le
  have ha : (0 : ℝ) ≤ (Nat.sqrt n : ℝ) := Nat.cast_nonneg _
  have hsq : (Nat.sqrt n : ℝ) ^ 2 ≤ (n : ℝ) := by exact_mod_cast Nat.sqrt_le' n
  have hsqrt_le : (Nat.sqrt n : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
    calc (Nat.sqrt n : ℝ) = (Nat.sqrt n : ℝ) ^ ((2 : ℕ) * (1 / 2 : ℝ)) := by norm_num
      _ = ((Nat.sqrt n : ℝ) ^ 2) ^ (1 / 2 : ℝ) := Real.rpow_natCast_mul ha 2 (1 / 2 : ℝ)
      _ ≤ (n : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (sq_nonneg _) hsq (by norm_num)
  have hone_le : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
    calc (1 : ℝ) = (1 : ℝ) ^ (1 / 2 : ℝ) := by norm_num
      _ ≤ (n : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow zero_le_one hn1 (by norm_num)
  have hsum_le : (Nat.sqrt n : ℝ) + 1 ≤ 2 * (n : ℝ) ^ (1 / 2 : ℝ) := by linarith
  have hpow4_nonneg : (0 : ℝ) ≤ 128 * (n : ℝ) ^ 4 := by positivity
  have hrpow : (n : ℝ) ^ 4 * (n : ℝ) ^ (1 / 2 : ℝ) = (n : ℝ) ^ (9 / 2 : ℝ) := by
    rw [← Real.rpow_natCast (n : ℝ) 4, ← Real.rpow_add hn_pos _ _]; norm_num
  calc ((mongeInfOTSolver C).ops : ℝ)
      ≤ 128 * (n : ℝ) ^ 4 * ((Nat.sqrt n : ℝ) + 1) := hnat
    _ ≤ 128 * (n : ℝ) ^ 4 * (2 * (n : ℝ) ^ (1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left hsum_le hpow4_nonneg
    _ = 256 * ((n : ℝ) ^ 4 * (n : ℝ) ^ (1 / 2 : ℝ)) := by ring
    _ = 256 * (n : ℝ) ^ (9 / 2 : ℝ) := by rw [hrpow]

/-- Quadratic `O(n^2)` memory footprint of the sorted index array `(argsortMatrix C).1` maintained
by `mongeInfOTSolver`. -/
theorem mongeInfOTSolver_mem_cells_eq {n : ℕ} (C : Fin n → Fin n → ℝ) :
    (argsortMatrix C).1.length = n * n :=
  argsortMatrix_length C

end Complexity

/-! ### 5. Concrete Non-Diagonal $2 \times 2$ and $3 \times 3$ Examples -/

section Examples

private lemma le_mongeDiscreteObj_of_ge {n : ℕ} [NeZero n] (C : Fin n → Fin n → ℝ)
    (σ : Equiv.Perm (Fin n)) (i j : Fin n) (hij : σ i = j) {v : ℝ} (hv : v ≤ C i j) :
    v ≤ mongeDiscreteObj C σ :=
  hv.trans (hij ▸ MeasureTheory.le_mongeSupCost C σ i)

private lemma mongeDiscreteObj_le_iff {n : ℕ} [NeZero n] {C : Fin n → Fin n → ℝ}
    {σ : Equiv.Perm (Fin n)} {r : ℝ} :
    mongeDiscreteObj C σ ≤ r ↔ ∀ i : Fin n, C i (σ i) ≤ r :=
  MeasureTheory.mongeSupCost_le_iff

private lemma step_eq_of_unique_val {n : ℕ} [NeZero n] (C : Fin n → Fin n → ℝ) (v : ℝ)
    (hval : (mongeInfOTSolver C).val = v)
    (huniq : ∀ p q : Fin n × Fin n, C p.1 p.2 = v → C q.1 q.2 = v → p = q)
    (s : Finset (Fin n × Fin n)) (hs : ∀ p : Fin n × Fin n, p ∈ s ↔ C p.1 p.2 < v) :
    (mongeInfOTSolver C).step = s.card + 1 := by
  set pairs := (argsortMatrix C).1
  set k := (mongeInfOTSolver C).step
  obtain ⟨_, _⟩ := mongeInfOTSolver_step_bounds C
  have hk_lt : k - 1 < pairs.length := mongeInfOTSolver_sub_one_lt_length C
  have hcell : C (pairs[k - 1]'hk_lt).1 (pairs[k - 1]'hk_lt).2 = v :=
    (mongeInfOTSolver_val_eq C).symm.trans hval
  have hfin_eq : (pairs.take (k - 1)).toFinset = s := by
    ext p; rw [List.mem_toFinset, hs p]
    refine ⟨fun hp ↦ ?_, fun hltv ↦ ?_⟩
    · obtain ⟨j, hj, rfl⟩ := List.mem_take_iff_getElem.mp hp
      have hj_lt : j < k - 1 := lt_of_lt_of_le hj (Nat.min_le_left _ _)
      have hle := argsortMatrix_mono C hj_lt.le hk_lt
      have hne_val : C (pairs[j]'(by omega)).1 (pairs[j]'(by omega)).2 ≠ v := fun heqv ↦ by
        have hidx := (List.Nodup.getElem_inj_iff (argsortMatrix_nodup C)).mp (huniq _ _ heqv hcell)
        omega
      exact lt_of_le_of_ne (hle.trans_eq hcell) hne_val
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp (mem_argsortMatrix C p)
      have hj_lt : j < k - 1 := by
        by_contra hge; linarith [argsortMatrix_mono C (Nat.le_of_not_lt hge) hj]
      exact List.mem_take_iff_getElem.mpr ⟨j, by omega, rfl⟩
  have hcard : (pairs.take (k - 1)).toFinset.card = (pairs.take (k - 1)).length :=
    List.toFinset_card_of_nodup (argsortMatrix_nodup C).take
  have hlen_take : (pairs.take (k - 1)).length = k - 1 :=
    List.length_take_of_le (by rw [argsortMatrix_length]; omega)
  have hscard : s.card = k - 1 := by rw [← hfin_eq, hcard, hlen_take]
  omega

/-- Concrete `2 × 2` cost matrix `![![1, 2], ![1, 5]]` whose greedy row-minimum choices `(0, 0)` and
`(1, 0)` collide on column `0`, forcing the optimal off-diagonal permutation `Equiv.swap 0 1` with
bottleneck cost `2` at stopping step `k = 3`. -/
def bottleneckExample2 : Fin 2 → Fin 2 → ℝ := ![![1, 2], ![1, 5]]

/-- On `bottleneckExample2`, greedy row-minima collide at column `0`, the identity permutation has
sub-optimal cost `5`, and `mongeInfOTSolver` returns optimal value `2`, permutation
`Equiv.swap 0 1`, and stopping step `3`. -/
theorem mongeInfOTSolver_bottleneckExample2 :
    let res := mongeInfOTSolver bottleneckExample2
    mongeDiscreteObj bottleneckExample2 (Equiv.refl (Fin 2)) = 5 ∧
      mongeDiscreteOpt bottleneckExample2 = 2 ∧
      res.val = 2 ∧ res.perm = Equiv.swap 0 1 ∧ res.step = 3 := by
  dsimp only
  have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
  have hrefl : mongeDiscreteObj bottleneckExample2 (Equiv.refl (Fin 2)) = 5 :=
    le_antisymm
      (mongeDiscreteObj_le_iff.mpr fun i ↦ by fin_cases i <;> norm_num [bottleneckExample2])
      (le_mongeDiscreteObj_of_ge _ _ 1 1 rfl (by norm_num [bottleneckExample2]))
  have hswap : mongeDiscreteObj bottleneckExample2 (Equiv.swap 0 1) = 2 :=
    le_antisymm
      (mongeDiscreteObj_le_iff.mpr fun i ↦ by fin_cases i <;> norm_num [bottleneckExample2])
      (le_mongeDiscreteObj_of_ge _ _ 0 1 (by decide) (by norm_num [bottleneckExample2]))
  have hall : ∀ σ : Equiv.Perm (Fin 2), 2 ≤ mongeDiscreteObj bottleneckExample2 σ := fun σ ↦ by
    rcases hfin2 (σ 0) with hσ0 | hσ0
    · rcases hfin2 (σ 1) with h10 | h11
      · exact absurd (σ.injective (hσ0.trans h10.symm)) (by decide)
      · exact le_mongeDiscreteObj_of_ge _ σ 1 1 h11 (by norm_num [bottleneckExample2])
    · exact le_mongeDiscreteObj_of_ge _ σ 0 1 hσ0 (by norm_num [bottleneckExample2])
  have hopt : mongeDiscreteOpt bottleneckExample2 = 2 :=
    le_antisymm ((MeasureTheory.minMongeSupCost_le _ (Equiv.swap 0 1)).trans_eq hswap)
      (MeasureTheory.le_minMongeSupCost hall)
  obtain ⟨hval_opt, hperm_opt⟩ := mongeInfOTSolver_correct bottleneckExample2
  have hval : (mongeInfOTSolver bottleneckExample2).val = 2 := hval_opt.trans hopt
  have hperm_obj : mongeDiscreteObj bottleneckExample2 (mongeInfOTSolver bottleneckExample2).perm =
      2 := hperm_opt.trans hopt
  have hperm : (mongeInfOTSolver bottleneckExample2).perm = Equiv.swap 0 1 := by
    set σ := (mongeInfOTSolver bottleneckExample2).perm
    have hσ1 : σ 1 = 0 := (hfin2 (σ 1)).resolve_right fun h11 ↦ by
      linarith [hperm_obj, le_mongeDiscreteObj_of_ge bottleneckExample2 σ 1 1 h11
        (by norm_num [bottleneckExample2] : (5 : ℝ) ≤ _)]
    have hσ0 : σ 0 = 1 := (hfin2 (σ 0)).resolve_left fun h00 ↦
      absurd (σ.injective (h00.trans hσ1.symm)) (by decide)
    refine Equiv.ext fun i ↦ ?_
    fin_cases i
    · exact hσ0.trans (by decide)
    · exact hσ1.trans (by decide)
  have hstep : (mongeInfOTSolver bottleneckExample2).step = 3 := by
    let s : Finset (Fin 2 × Fin 2) := {(0, 0), (1, 0)}
    have hs_card : s.card = 2 := by decide
    have hunic : ∀ p : Fin 2 × Fin 2, bottleneckExample2 p.1 p.2 = 2 → p = (0, 1) := by
      rintro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [bottleneckExample2]
    have hst := step_eq_of_unique_val bottleneckExample2 2 hval
      (fun p q hp hq ↦ (hunic p hp).trans (hunic q hq).symm) s fun ⟨i, j⟩ ↦ by
        fin_cases i <;> fin_cases j <;>
          norm_num [s, bottleneckExample2, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    omega
  exact ⟨hrefl, hopt, hval, hperm, hstep⟩

/-- Concrete `3 × 3` cost matrix `![![1, 6, 8], ![2, 7, 9], ![3, 4, 5]]` with distinct entries
`1..9` where all three row minima collide on column `0` and the 5-edge sublevel `{C ≤ 5}` exhibits a
Hall obstruction on rows `{0, 1}`, so `mongeInfOTSolver` stops at `k = 6` with optimal value `6` and
unique optimal permutation `Equiv.swap 0 1`. -/
def bottleneckExample3 : Fin 3 → Fin 3 → ℝ := ![![1, 6, 8], ![2, 7, 9], ![3, 4, 5]]

/-- On `bottleneckExample3`, the diagonal permutation has sub-optimal cost `7`, while
`mongeInfOTSolver` overcomes the 5-edge Hall obstruction to return optimal value `6`, unique optimal
permutation `Equiv.swap 0 1`, and stopping step `6`. -/
theorem mongeInfOTSolver_bottleneckExample3 :
    let res := mongeInfOTSolver bottleneckExample3
    mongeDiscreteObj bottleneckExample3 (Equiv.refl (Fin 3)) = 7 ∧
      mongeDiscreteOpt bottleneckExample3 = 6 ∧
      res.val = 6 ∧ res.perm = Equiv.swap 0 1 ∧ res.step = 6 := by
  dsimp only
  have hfin3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
  have hsw0 : Equiv.swap (0 : Fin 3) 1 0 = 1 := by decide
  have hsw1 : Equiv.swap (0 : Fin 3) 1 1 = 0 := by decide
  have hsw2 : Equiv.swap (0 : Fin 3) 1 2 = 2 := by decide
  have hrefl : mongeDiscreteObj bottleneckExample3 (Equiv.refl (Fin 3)) = 7 :=
    le_antisymm
      (mongeDiscreteObj_le_iff.mpr fun i ↦ by fin_cases i <;> norm_num [bottleneckExample3])
      (le_mongeDiscreteObj_of_ge _ _ 1 1 rfl (by norm_num [bottleneckExample3]))
  have hswap : mongeDiscreteObj bottleneckExample3 (Equiv.swap 0 1) = 6 := by
    refine le_antisymm (mongeDiscreteObj_le_iff.mpr fun i ↦ ?_)
      (le_mongeDiscreteObj_of_ge _ _ 0 1 hsw0 (by norm_num [bottleneckExample3]))
    rcases hfin3 i with rfl | rfl | rfl
    · rw [hsw0]; norm_num [bottleneckExample3]
    · rw [hsw1]; norm_num [bottleneckExample3]
    · rw [hsw2]; norm_num [bottleneckExample3]
  have hall : ∀ σ : Equiv.Perm (Fin 3), 6 ≤ mongeDiscreteObj bottleneckExample3 σ := fun σ ↦ by
    by_cases h0 : σ 0 = 0
    · rcases hfin3 (σ 1) with hj0 | hj1 | hj2
      · exact absurd (σ.injective (h0.trans hj0.symm)) (by decide)
      · exact le_mongeDiscreteObj_of_ge _ σ 1 1 hj1 (by norm_num [bottleneckExample3])
      · exact le_mongeDiscreteObj_of_ge _ σ 1 2 hj2 (by norm_num [bottleneckExample3])
    · rcases hfin3 (σ 0) with hj0 | hj1 | hj2
      · exact (h0 hj0).elim
      · exact le_mongeDiscreteObj_of_ge _ σ 0 1 hj1 (by norm_num [bottleneckExample3])
      · exact le_mongeDiscreteObj_of_ge _ σ 0 2 hj2 (by norm_num [bottleneckExample3])
  have hopt : mongeDiscreteOpt bottleneckExample3 = 6 :=
    le_antisymm ((MeasureTheory.minMongeSupCost_le _ (Equiv.swap 0 1)).trans_eq hswap)
      (MeasureTheory.le_minMongeSupCost hall)
  obtain ⟨hval_opt, hperm_opt⟩ := mongeInfOTSolver_correct bottleneckExample3
  have hval : (mongeInfOTSolver bottleneckExample3).val = 6 := hval_opt.trans hopt
  have hperm_obj : mongeDiscreteObj bottleneckExample3 (mongeInfOTSolver bottleneckExample3).perm =
      6 := hperm_opt.trans hopt
  have hperm : (mongeInfOTSolver bottleneckExample3).perm = Equiv.swap 0 1 := by
    set σ := (mongeInfOTSolver bottleneckExample3).perm
    have hσ1 : σ 1 = 0 := by
      rcases hfin3 (σ 1) with h0 | h1 | h2
      · exact h0
      · linarith [hperm_obj, le_mongeDiscreteObj_of_ge bottleneckExample3 σ 1 1 h1
          (by norm_num [bottleneckExample3] : (7 : ℝ) ≤ _)]
      · linarith [hperm_obj, le_mongeDiscreteObj_of_ge bottleneckExample3 σ 1 2 h2
          (by norm_num [bottleneckExample3] : (9 : ℝ) ≤ _)]
    have hσ0 : σ 0 = 1 := by
      rcases hfin3 (σ 0) with h0 | h1 | h2
      · exact absurd (σ.injective (h0.trans hσ1.symm)) (by decide)
      · exact h1
      · linarith [hperm_obj, le_mongeDiscreteObj_of_ge bottleneckExample3 σ 0 2 h2
          (by norm_num [bottleneckExample3] : (8 : ℝ) ≤ _)]
    have hσ2 : σ 2 = 2 := by
      rcases hfin3 (σ 2) with h0 | h1 | h2
      · exact absurd (σ.injective (h0.trans hσ1.symm)) (by decide)
      · exact absurd (σ.injective (h1.trans hσ0.symm)) (by decide)
      · exact h2
    refine Equiv.ext fun i ↦ ?_
    fin_cases i
    · exact hσ0.trans hsw0.symm
    · exact hσ1.trans hsw1.symm
    · exact hσ2.trans hsw2.symm
  have hstep : (mongeInfOTSolver bottleneckExample3).step = 6 := by
    let s : Finset (Fin 3 × Fin 3) := {(0, 0), (1, 0), (2, 0), (2, 1), (2, 2)}
    have hs_card : s.card = 5 := by decide
    have hunic : ∀ p : Fin 3 × Fin 3, bottleneckExample3 p.1 p.2 = 6 → p = (0, 1) := by
      rintro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [bottleneckExample3]
    have hst := step_eq_of_unique_val bottleneckExample3 6 hval
      (fun p q hp hq ↦ (hunic p hp).trans (hunic q hq).symm) s fun ⟨i, j⟩ ↦ by
        fin_cases i <;> fin_cases j <;>
          norm_num [s, bottleneckExample3, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    omega
  exact ⟨hrefl, hopt, hval, hperm, hstep⟩

end Examples

end Papers.arxiv_2304_13467
