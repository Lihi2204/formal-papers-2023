module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Naoki Marumo, Takeru Matsuda, and Yuto Miyatake, "Modelling the discretization error of initial
value problems using the Wishart distribution", arXiv:2306.04084 (v2),
https://arxiv.org/abs/2306.04084v2. Original paper copyright (c) 2023 Naoki Marumo, Takeru Matsuda,
and Yuto Miyatake, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2306_04084.DualOptimality
public import Papers.arxiv_2306_04084.RootSubproblem

/-!
# Dual Block Coordinate Ascent Algorithm (Algorithm 1, `arXiv:2306.04084v2`)

This module formalizes Section 3.2 and Algorithm 1 of Naoki Marumo, Takeru
Matsuda, and Yuto Miyatake, *Modelling the discretization error of initial value problems using
the Wishart distribution* (`arXiv:2306.04084v2`, <https://arxiv.org/abs/2306.04084v2>,
`arxiv_v2.tex`, lines 438–583):

1. **Feasible initialization ( `(8)`, lines 450–459 & 557–564)**:
   When every sample matrix $S_i \succ O$, the zero arc family $Y = 0$ is dual-feasible
   (`dagDualFeasible_zero`). For general positive-semidefinite (possibly singular)
   $S_i \succeq O$, `posSemidef_isUnit_det_iff_posDef` characterizes nonsingularity by strict
   positive definiteness, and adding $\varepsilon I$ ($\varepsilon > 0$) along directed walks from
   the root $0$ to non-root vertices (`dagPathUpdate`, `dagMultiPathInit`, `alg1Init`) telescopes
   at intermediate vertices and shifts $\sum_{e \in E} b_{ie} Y_e$ by $-\varepsilon I$, yielding
   dual feasibility (`dagDualFeasible_alg1Init`, `exists_dagDualFeasible`).
2. **Block coordinate ascent reduction ( `(9)`,
   `(10)`,  `(11)`, lines 461–476 & 528–546)**:
   Defining the edge residual matrices $A, B$ (`dagEdgeResidual`) reduces single-edge maximization
   of `dagDualObj` (, `(6)`) over `dagDualFeasible` (`(8)`) to
   `subproblemOneSol` on interior arcs (`e = (i, j)`, `i, j ≠ 0`) and `subproblemTwoSol` on
   root-incident arcs (`e = (0, j)`, `j ≠ 0`).
3. **Algorithm 1 step, sweep, iteration, and fixed-point global optimality (,
   lines 553–583)**:
   Defines the single-edge update `alg1EdgeStep`, canonical edge order `alg1EdgeOrder` (root arcs
   before interior arcs), full sweep `alg1Sweep`, `N`-step iterate `alg1Iterate`, and recovered
   primal covariance estimate `alg1Output` (`(7)`). Proves preservation of `dagDualFeasible`,
   monotonicity of `dagDualObj` (`monotone_dagDualObj_alg1Iterate`), positive definiteness of
   `alg1Output`, strict stationarity (`alg1EdgeStep_eq_self_of_dagDualObj_le`), and fixed-point
   global optimality (`kkt_of_alg1EdgeStep_eq`, `isMinOn_dagPrimalRecovery_of_alg1Sweep_obj_le`,
   `isMinOn_dagPrimalRecovery_of_alg1Sweep_eq`) showing that at any non-increasing sweep, `Y`
   maximizes `(6)` and `Q̂ = dagPrimalRecovery G Γ k S Y` is the unique minimizer of `(4)`.

## Main declarations

All declarations live in `namespace Papers.arxiv_2306_04084`.

* **Path initialization & `alg1Init`**: `dagDualFeasible_zero`, `dagPathUpdate`,
  `dagPathUpdate_def`, `dagPathUpdate_apply`, `posSemidef_dagPathUpdate`,
  `sum_digraphIncidence_smul_dagPathUpdate`, `sum_digraphIncidence_smul_dagPathUpdate_self`,
  `sum_digraphIncidence_smul_dagPathUpdate_of_ne`,
  `sum_digraphIncidence_smul_dagPathUpdate_zero_self`, `dagMultiPathInit`, `dagMultiPathInit_def`,
  `dagMultiPathInit_apply`, `sum_digraphIncidence_smul_dagMultiPathInit`,
  `dagDualFeasible_dagMultiPathInit`, `exists_dagDualFeasible`,
  `posSemidef_isUnit_det_iff_posDef`, `alg1Init`, `alg1Init_def`, `alg1Init_apply`,
  `alg1Init_eq_zero_of_posDef`, `sum_digraphIncidence_smul_alg1Init`, `dagDualFeasible_alg1Init`.
* **Edge residuals & coordinate-ascent reductions**: `dagEdgeResidual`, `dagEdgeResidual_def`,
  `isSymm_dagEdgeResidual`, `dagDualFeasible_update_interior_iff`,
  `dagDualObj_update_interior_sub`, `dagDualFeasible_update_subproblemOneSol`,
  `isMaxOn_dagDualObj_update_subproblemOneSol`, `dagDualObj_le_update_subproblemOneSol`,
  `dagDualFeasible_update_root_iff`, `dagDualObj_update_root_sub`,
  `dagDualFeasible_update_subproblemTwoSol`, `isMaxOn_dagDualObj_update_subproblemTwoSol`,
  `dagDualObj_le_update_subproblemTwoSol`.
* **Algorithm 1 edge step, sweep, iteration & fixed-point optimality**: `alg1EdgeStep`,
  `alg1EdgeStep_def`, `alg1EdgeStep_root`, `alg1EdgeStep_interior`, `alg1EdgeStep_apply_of_ne`,
  `dagDualFeasible_alg1EdgeStep`, `isMaxOn_dagDualObj_alg1EdgeStep`, `dagDualObj_le_alg1EdgeStep`,
  `alg1EdgeStep_eq_self_of_dagDualObj_le`, `alg1EdgeOrder`, `alg1EdgeOrder_def`,
  `mem_alg1EdgeOrder`, `alg1Sweep`, `alg1Sweep_def`, `alg1Sweep_nil`, `alg1Sweep_cons`,
  `alg1Iterate`, `alg1Iterate_def`, `alg1Iterate_zero`, `alg1Iterate_succ`, `alg1Output`,
  `alg1Output_def`, `alg1Output_zero`, `alg1Output_succ`, `dagDualFeasible_alg1Sweep`,
  `dagDualObj_le_alg1Sweep`, `dagDualFeasible_alg1Iterate`, `monotone_dagDualObj_alg1Iterate`,
  `posDef_alg1Output`, `kkt_of_alg1EdgeStep_eq`, `forall_alg1EdgeStep_eq_of_alg1Sweep_obj_le`,
  `isMinOn_dagPrimalRecovery_of_alg1Sweep_obj_le`, `isMinOn_dagPrimalRecovery_of_alg1Sweep_eq`.

## Source correspondence

* `arxiv_v2.tex` (`arXiv:2306.04084v2`, Section 3.2, lines
  438–583):
  * Lines 450–459 & Algorithm 1 lines 557–564: `dagDualFeasible_zero`,
    `dagPathUpdate`, `sum_digraphIncidence_smul_dagPathUpdate`, `dagMultiPathInit`,
    `dagDualFeasible_dagMultiPathInit`, `exists_dagDualFeasible`,
    `posSemidef_isUnit_det_iff_posDef`, `alg1Init`, `dagDualFeasible_alg1Init`.
  * Lines 461–476 ( `(9)`,  `(10)`) & Algorithm 1
    lines 572–575: `dagEdgeResidual`, `dagDualFeasible_update_interior_iff`,
    `dagDualObj_update_interior_sub`, `dagDualFeasible_update_subproblemOneSol`,
    `isMaxOn_dagDualObj_update_subproblemOneSol`, `dagDualObj_le_update_subproblemOneSol`.
  * Lines 528–546 ( `(11)`) & Algorithm 1 lines 567–571:
    `dagDualFeasible_update_root_iff`, `dagDualObj_update_root_sub`,
    `dagDualFeasible_update_subproblemTwoSol`, `isMaxOn_dagDualObj_update_subproblemTwoSol`,
    `dagDualObj_le_update_subproblemTwoSol`.
  * Algorithm 1 lines 565–581 & global convergence/KKT recovery `(4)`, `(6)`,
    `(7)`: `alg1EdgeStep`, `alg1EdgeOrder`, `alg1Sweep`, `alg1Iterate`, `alg1Output`,
    `dagDualFeasible_alg1Iterate`, `monotone_dagDualObj_alg1Iterate`, `posDef_alg1Output`,
    `kkt_of_alg1EdgeStep_eq`, `forall_alg1EdgeStep_eq_of_alg1Sweep_obj_le`,
    `isMinOn_dagPrimalRecovery_of_alg1Sweep_obj_le`, `isMinOn_dagPrimalRecovery_of_alg1Sweep_eq`.

## Formalization Notes

None in this module; see `Papers/arxiv_2306_04084/RootSubproblem.lean` and
`README.md#formalization-notes` for the two Section 3.2 statement/proof discrepancies.
-/

public section

namespace Papers.arxiv_2306_04084

noncomputable section

open Finset Function
open scoped MatrixOrder

/-! ### 1. Feasible Starting Point & Path Initialization (Algorithm 1 Lines 557–564) -/

section PathInitialization

/-- When `∀ i, 0 < k i` and every sample matrix `S i` is strictly positive definite, the zero arc
family `Y = 0` is dual-feasible for `\eqref{eq:constraint_dual}` (`(8)`, line 451). -/
theorem dagDualFeasible_zero {p n : ℕ} (G : Digraph (Fin (n + 1)))
    {k : Fin n → ℝ} (hk : ∀ i, 0 < k i)
    {S : Fin n → Matrix (Fin p) (Fin p) ℝ} (hS : ∀ i, (S i).PosDef) :
    dagDualFeasible G k S 0 := by
  rw [dagDualFeasible_iff]
  refine ⟨fun _ ↦ Matrix.PosSemidef.zero, fun i ↦ ?_⟩
  simp only [Pi.zero_apply, smul_zero, Finset.sum_const_zero, sub_zero]
  exact (hS i).smul (hk i)

/-- Single-path dual initialization update (line 453 and Algorithm 1 line 563): increments `Y e`
by `ε • 1` along each traversal of `e` in a directed walk `w` on `G`. -/
def dagPathUpdate {p n : ℕ} {G : Digraph (Fin (n + 1))}
    (Y : G.arcSet → Matrix (Fin p) (Fin p) ℝ) {u v : Fin (n + 1)}
    (w : TauCeti.ArrowWalk G.AdjHom u v) (ε : ℝ) : G.arcSet → Matrix (Fin p) (Fin p) ℝ :=
  fun e ↦ Y e + ((walkEdgeCount w e : ℝ) * ε) • (1 : Matrix (Fin p) (Fin p) ℝ)

/-- Definitional unfolding of `dagPathUpdate`. -/
theorem dagPathUpdate_def {p n : ℕ} {G : Digraph (Fin (n + 1))}
    (Y : G.arcSet → Matrix (Fin p) (Fin p) ℝ) {u v : Fin (n + 1)}
    (w : TauCeti.ArrowWalk G.AdjHom u v) (ε : ℝ) :
    dagPathUpdate Y w ε =
      fun e ↦ Y e + ((walkEdgeCount w e : ℝ) * ε) • (1 : Matrix (Fin p) (Fin p) ℝ) :=
  (rfl)

/-- Pointwise evaluation of `dagPathUpdate`. -/
@[simp]
theorem dagPathUpdate_apply {p n : ℕ} {G : Digraph (Fin (n + 1))}
    (Y : G.arcSet → Matrix (Fin p) (Fin p) ℝ) {u v : Fin (n + 1)}
    (w : TauCeti.ArrowWalk G.AdjHom u v) (ε : ℝ) (e : G.arcSet) :
    dagPathUpdate Y w ε e =
      Y e + ((walkEdgeCount w e : ℝ) * ε) • (1 : Matrix (Fin p) (Fin p) ℝ) :=
  (rfl)

/-- Updating a positive-semidefinite arc family `Y` along any directed walk `w` with step size
`0 ≤ ε` preserves positive semidefiniteness on every arc. -/
theorem posSemidef_dagPathUpdate {p n : ℕ} {G : Digraph (Fin (n + 1))}
    {Y : G.arcSet → Matrix (Fin p) (Fin p) ℝ} (hY : ∀ e, (Y e).PosSemidef)
    {u v : Fin (n + 1)} (w : TauCeti.ArrowWalk G.AdjHom u v) {ε : ℝ} (hε : 0 ≤ ε) :
    ∀ e : G.arcSet, (dagPathUpdate Y w ε e).PosSemidef := fun e ↦
  (hY e).add (Matrix.PosSemidef.one.smul (mul_nonneg (Nat.cast_nonneg _) hε))

/-- Incidence telescoping along a root-to-`i.succ` walk update (lines 455–457): in a loopless
digraph `G`, updating `Y` along a directed walk `w` from `0` to `i.succ` subtracts `ε • 1` from
the incidence sum at vertex `i.succ` and leaves the incidence sum at every other non-root vertex
`j.succ` (`j ≠ i`) unchanged. -/
theorem sum_digraphIncidence_smul_dagPathUpdate {p n : ℕ} {G : Digraph (Fin (n + 1))}
    (hG : G.IsLoopless) (i : Fin n) (w : TauCeti.ArrowWalk G.AdjHom 0 i.succ)
    (Y : G.arcSet → Matrix (Fin p) (Fin p) ℝ) (ε : ℝ) (j : Fin n) :
    ∑ e : G.arcSet, digraphIncidence G j.succ e • dagPathUpdate Y w ε e =
      (∑ e : G.arcSet, digraphIncidence G j.succ e • Y e) -
        if j = i then ε • (1 : Matrix (Fin p) (Fin p) ℝ) else 0 := by
  simp_rw [dagPathUpdate_apply, smul_add, Finset.sum_add_distrib]
  have hshift :
      ∑ e : G.arcSet,
          digraphIncidence G j.succ e •
            (((walkEdgeCount w e : ℝ) * ε) • (1 : Matrix (Fin p) (Fin p) ℝ)) =
        -(if j = i then ε • (1 : Matrix (Fin p) (Fin p) ℝ) else 0) := by
    have hpull :
        ∑ e : G.arcSet,
            digraphIncidence G j.succ e •
              (((walkEdgeCount w e : ℝ) * ε) • (1 : Matrix (Fin p) (Fin p) ℝ)) =
          ((∑ e : G.arcSet, (walkEdgeCount w e : ℝ) * digraphIncidence G j.succ e) * ε) •
            (1 : Matrix (Fin p) (Fin p) ℝ) := by
      rw [Finset.sum_mul, Finset.sum_smul]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [smul_smul]; congr 1; ring
    rw [hpull, sum_walkEdgeCount_smul_digraphIncidence hG (Fin.succ_ne_zero i) w j.succ]
    simp only [Fin.succ_ne_zero, ↓reduceIte, Fin.succ_inj]
    split_ifs <;> simp [neg_smul]
  rw [hshift, sub_eq_add_neg]

/-- At the target vertex `i.succ`, a path update along `w : 0 ↝ i.succ` shifts the incidence sum
by `-ε • 1`. -/
theorem sum_digraphIncidence_smul_dagPathUpdate_self {p n : ℕ} {G : Digraph (Fin (n + 1))}
    (hG : G.IsLoopless) (i : Fin n) (w : TauCeti.ArrowWalk G.AdjHom 0 i.succ)
    (Y : G.arcSet → Matrix (Fin p) (Fin p) ℝ) (ε : ℝ) :
    ∑ e : G.arcSet, digraphIncidence G i.succ e • dagPathUpdate Y w ε e =
      (∑ e : G.arcSet, digraphIncidence G i.succ e • Y e) -
        ε • (1 : Matrix (Fin p) (Fin p) ℝ) := by
  simpa using sum_digraphIncidence_smul_dagPathUpdate hG i w Y ε i

/-- At any non-root vertex `j.succ` with `j ≠ i`, a path update along `w : 0 ↝ i.succ` leaves the
incidence sum invariant (line 457). -/
theorem sum_digraphIncidence_smul_dagPathUpdate_of_ne {p n : ℕ} {G : Digraph (Fin (n + 1))}
    (hG : G.IsLoopless) {i j : Fin n} (hji : j ≠ i) (w : TauCeti.ArrowWalk G.AdjHom 0 i.succ)
    (Y : G.arcSet → Matrix (Fin p) (Fin p) ℝ) (ε : ℝ) :
    ∑ e : G.arcSet, digraphIncidence G j.succ e • dagPathUpdate Y w ε e =
      ∑ e : G.arcSet, digraphIncidence G j.succ e • Y e := by
  simpa [hji] using sum_digraphIncidence_smul_dagPathUpdate hG i w Y ε j

/-- Starting from `Y = 0`, a path update along `w : 0 ↝ i.succ` produces incidence sum
`∑ e, b_{ie} Y_e = -ε • 1` at `i.succ` (line 455). -/
theorem sum_digraphIncidence_smul_dagPathUpdate_zero_self {p n : ℕ} {G : Digraph (Fin (n + 1))}
    (hG : G.IsLoopless) (i : Fin n) (w : TauCeti.ArrowWalk G.AdjHom 0 i.succ) (ε : ℝ) :
    ∑ e : G.arcSet,
        digraphIncidence G i.succ e •
          dagPathUpdate (0 : G.arcSet → Matrix (Fin p) (Fin p) ℝ) w ε e =
      -ε • (1 : Matrix (Fin p) (Fin p) ℝ) := by
  rw [sum_digraphIncidence_smul_dagPathUpdate_self hG i w 0 ε]; simp [neg_smul]

/-- Multi-path dual initialization accumulating `ε • 1` along root-to-vertex walks `w i` for
every non-root vertex `i.succ`. -/
def dagMultiPathInit {p n : ℕ} {G : Digraph (Fin (n + 1))}
    (w : ∀ i : Fin n, TauCeti.ArrowWalk G.AdjHom 0 i.succ) (ε : ℝ) :
    G.arcSet → Matrix (Fin p) (Fin p) ℝ :=
  fun e ↦ (∑ i : Fin n, (walkEdgeCount (w i) e : ℝ) * ε) • (1 : Matrix (Fin p) (Fin p) ℝ)

/-- Definitional unfolding of `dagMultiPathInit`. -/
theorem dagMultiPathInit_def {p n : ℕ} {G : Digraph (Fin (n + 1))}
    (w : ∀ i : Fin n, TauCeti.ArrowWalk G.AdjHom 0 i.succ) (ε : ℝ) :
    dagMultiPathInit (p := p) w ε =
      fun e ↦ (∑ i : Fin n, (walkEdgeCount (w i) e : ℝ) * ε) •
        (1 : Matrix (Fin p) (Fin p) ℝ) :=
  (rfl)

/-- Pointwise evaluation of `dagMultiPathInit`. -/
@[simp]
theorem dagMultiPathInit_apply {p n : ℕ} {G : Digraph (Fin (n + 1))}
    (w : ∀ i : Fin n, TauCeti.ArrowWalk G.AdjHom 0 i.succ) (ε : ℝ) (e : G.arcSet) :
    dagMultiPathInit (p := p) w ε e =
      (∑ i : Fin n, (walkEdgeCount (w i) e : ℝ) * ε) • (1 : Matrix (Fin p) (Fin p) ℝ) :=
  (rfl)

/-- In a loopless digraph `G`, `dagMultiPathInit w ε` satisfies
`∑ e : G.arcSet, digraphIncidence G i.succ e • dagMultiPathInit w ε e = -ε • 1` at every non-root
vertex `i.succ`. -/
theorem sum_digraphIncidence_smul_dagMultiPathInit {p n : ℕ} {G : Digraph (Fin (n + 1))}
    (hG : G.IsLoopless) (w : ∀ i : Fin n, TauCeti.ArrowWalk G.AdjHom 0 i.succ)
    (ε : ℝ) (i : Fin n) :
    ∑ e : G.arcSet, digraphIncidence G i.succ e • dagMultiPathInit (p := p) w ε e =
      -ε • (1 : Matrix (Fin p) (Fin p) ℝ) := by
  have hpull :
      ∑ e : G.arcSet, digraphIncidence G i.succ e • dagMultiPathInit (p := p) w ε e =
        (∑ m : Fin n,
            (∑ e : G.arcSet, (walkEdgeCount (w m) e : ℝ) * digraphIncidence G i.succ e) * ε) •
          (1 : Matrix (Fin p) (Fin p) ℝ) := by
    simp_rw [dagMultiPathInit_apply, smul_smul, ← Finset.sum_smul]
    congr 1
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun e _ ↦ by ring
  rw [hpull]
  have hinner : ∀ m : Fin n,
      (∑ e : G.arcSet, (walkEdgeCount (w m) e : ℝ) * digraphIncidence G i.succ e) * ε =
        if i = m then -ε else 0 := fun m ↦ by
    rw [sum_walkEdgeCount_smul_digraphIncidence hG (Fin.succ_ne_zero m) (w m) i.succ]
    simp only [Fin.succ_ne_zero, ↓reduceIte, Fin.succ_inj]
    split_ifs <;> ring
  simp [hinner, neg_smul]

/-- For any loopless digraph `G`, positive weights `∀ i, 0 < k i`, positive-semidefinite (possibly
singular) sample matrices `∀ i, (S i).PosSemidef`, step size `0 < ε`, and root-to-vertex walks
`w`, `dagMultiPathInit w ε` is dual-feasible (lines 455–458). -/
theorem dagDualFeasible_dagMultiPathInit {p n : ℕ} {G : Digraph (Fin (n + 1))}
    (hG : G.IsLoopless) {k : Fin n → ℝ} (hk : ∀ i, 0 < k i)
    {S : Fin n → Matrix (Fin p) (Fin p) ℝ} (hS : ∀ i, (S i).PosSemidef)
    (w : ∀ i : Fin n, TauCeti.ArrowWalk G.AdjHom 0 i.succ) {ε : ℝ} (hε : 0 < ε) :
    dagDualFeasible G k S (dagMultiPathInit w ε) := by
  rw [dagDualFeasible_iff]
  refine ⟨fun e ↦ Matrix.PosSemidef.one.smul
    (Finset.sum_nonneg fun m _ ↦ mul_nonneg (Nat.cast_nonneg _) hε.le), fun i ↦ ?_⟩
  rw [sum_digraphIncidence_smul_dagMultiPathInit hG w ε i, neg_smul, sub_neg_eq_add, add_comm]
  exact (Matrix.PosDef.one.smul hε).add_posSemidef ((hS i).smul (hk i).le)

private lemma nonempty_arrowWalk_of_reflTransGen {n : ℕ} {G : Digraph (Fin (n + 1))}
    {u v : Fin (n + 1)} (h : Relation.ReflTransGen G.Adj u v) :
    Nonempty (TauCeti.ArrowWalk G.AdjHom u v) := by
  induction h with
  | refl => exact ⟨TauCeti.ArrowWalk.nil u⟩
  | @tail x y _ hxy ih => obtain ⟨w⟩ := ih; exact ⟨w.cons ⟨hxy⟩⟩

/-- **Existence of a dual-feasible starting point**: on any rooted DAG `G` with positive weights
`∀ i, 0 < k i` and positive-semidefinite (even singular) sample matrices `∀ i, (S i).PosSemidef`,
there exists a dual-feasible arc family `Y` (lines 452–459). -/
theorem exists_dagDualFeasible {p n : ℕ} {G : Digraph (Fin (n + 1))}
    (hG : IsRootedDag G) {k : Fin n → ℝ} (hk : ∀ i, 0 < k i)
    {S : Fin n → Matrix (Fin p) (Fin p) ℝ} (hS : ∀ i, (S i).PosSemidef) :
    ∃ Y : G.arcSet → Matrix (Fin p) (Fin p) ℝ, dagDualFeasible G k S Y := by
  let w : ∀ i : Fin n, TauCeti.ArrowWalk G.AdjHom 0 i.succ := fun i ↦
    Classical.choice (nonempty_arrowWalk_of_reflTransGen ((isRootedDag_iff.mp hG).2 i.succ))
  exact ⟨dagMultiPathInit w 1,
    dagDualFeasible_dagMultiPathInit hG.isLoopless hk hS w zero_lt_one⟩

/-- For a positive-semidefinite real matrix `M`, nonsingularity (`IsUnit M.det`) is equivalent to
strict positive definiteness (`M.PosDef`). -/
theorem posSemidef_isUnit_det_iff_posDef {p : ℕ} {M : Matrix (Fin p) (Fin p) ℝ}
    (hM : M.PosSemidef) : IsUnit M.det ↔ M.PosDef := by
  rw [isUnit_iff_ne_zero, hM.posDef_iff_det_ne_zero]

section Alg1Init

/-- Algorithm 1 dual-feasible initialization (lines 557–564): starts from `Y = 0` and adds
`ε • 1` along a chosen root-to-`i.succ` walk `w i` for each non-root vertex `i` whose sample
matrix `S i` is singular (`¬ IsUnit (S i).det`). -/
def alg1Init {p n : ℕ} (G : Digraph (Fin (n + 1))) (S : Fin n → Matrix (Fin p) (Fin p) ℝ)
    (w : ∀ i : Fin n, TauCeti.ArrowWalk G.AdjHom 0 i.succ) (ε : ℝ) :
    G.arcSet → Matrix (Fin p) (Fin p) ℝ := by
  classical
  exact fun e ↦
    (∑ i : Fin n, if ¬ IsUnit (S i).det then (walkEdgeCount (w i) e : ℝ) * ε else 0) •
      (1 : Matrix (Fin p) (Fin p) ℝ)

/-- Definitional unfolding of `alg1Init`. -/
theorem alg1Init_def {p n : ℕ} (G : Digraph (Fin (n + 1)))
    (S : Fin n → Matrix (Fin p) (Fin p) ℝ)
    (w : ∀ i : Fin n, TauCeti.ArrowWalk G.AdjHom 0 i.succ) (ε : ℝ)
    [∀ i, Decidable (IsUnit (S i).det)] :
    alg1Init (p := p) G S w ε =
      fun e ↦
        (∑ i : Fin n, if ¬ IsUnit (S i).det then (walkEdgeCount (w i) e : ℝ) * ε else 0) •
          (1 : Matrix (Fin p) (Fin p) ℝ) := by
  funext e
  change (∑ i : Fin n, _) • (1 : Matrix (Fin p) (Fin p) ℝ) = _
  congr! 2 with i _
  split_ifs <;> rfl

/-- Pointwise evaluation of `alg1Init`. -/
@[simp]
theorem alg1Init_apply {p n : ℕ} (G : Digraph (Fin (n + 1)))
    (S : Fin n → Matrix (Fin p) (Fin p) ℝ)
    (w : ∀ i : Fin n, TauCeti.ArrowWalk G.AdjHom 0 i.succ) (ε : ℝ) (e : G.arcSet) :
    alg1Init G S w ε e =
      (∑ i : Fin n, if (S i).det = 0 then (walkEdgeCount (w i) e : ℝ) * ε else 0) •
        (1 : Matrix (Fin p) (Fin p) ℝ) := by
  classical
  rw [alg1Init_def G S w ε]
  dsimp only
  congr! 2 with i _
  by_cases h0 : (S i).det = 0
  · simp [h0]
  · simp [h0]

/-- When all sample matrices `S i` are strictly positive definite, `alg1Init` produces the zero
arc family `0` (matching line 451 and lines 557–564 of Algorithm 1). -/
theorem alg1Init_eq_zero_of_posDef {p n : ℕ} (G : Digraph (Fin (n + 1)))
    {S : Fin n → Matrix (Fin p) (Fin p) ℝ} (hS : ∀ i, (S i).PosDef)
    (w : ∀ i : Fin n, TauCeti.ArrowWalk G.AdjHom 0 i.succ) (ε : ℝ) :
    alg1Init G S w ε = 0 := by
  classical
  funext e
  have hdet : ∀ i : Fin n, (S i).det ≠ 0 :=
    fun i ↦ ((posSemidef_isUnit_det_iff_posDef (hS i).posSemidef).mpr (hS i)).ne_zero
  simp [hdet]

/-- In a loopless digraph `G`, the incidence sum of `alg1Init G S w ε` at `i.succ` vanishes when
`IsUnit (S i).det` and equals `-ε • 1` when `S i` is singular. -/
theorem sum_digraphIncidence_smul_alg1Init {p n : ℕ} {G : Digraph (Fin (n + 1))}
    (hG : G.IsLoopless) (S : Fin n → Matrix (Fin p) (Fin p) ℝ)
    (w : ∀ i : Fin n, TauCeti.ArrowWalk G.AdjHom 0 i.succ) (ε : ℝ) (i : Fin n)
    [Decidable (IsUnit (S i).det)] :
    ∑ e : G.arcSet, digraphIncidence G i.succ e • alg1Init G S w ε e =
      if IsUnit (S i).det then 0 else -ε • (1 : Matrix (Fin p) (Fin p) ℝ) := by
  classical
  have hpull :
      ∑ e : G.arcSet, digraphIncidence G i.succ e • alg1Init G S w ε e =
        (∑ m : Fin n,
            (∑ e : G.arcSet, (walkEdgeCount (w m) e : ℝ) * digraphIncidence G i.succ e) *
              (if (S m).det = 0 then ε else 0)) •
          (1 : Matrix (Fin p) (Fin p) ℝ) := by
    simp_rw [alg1Init_apply, smul_smul, ← Finset.sum_smul]
    congr 1
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun e _ ↦ ?_
    by_cases hm : (S m).det = 0
    · simp only [hm, ↓reduceIte]; ring
    · simp only [hm, ↓reduceIte, mul_zero]
  rw [hpull]
  have hinner : ∀ m : Fin n,
      (∑ e : G.arcSet, (walkEdgeCount (w m) e : ℝ) * digraphIncidence G i.succ e) *
          (if (S m).det = 0 then ε else 0) =
        if i = m then (if (S m).det = 0 then -ε else 0) else 0 := fun m ↦ by
    rw [sum_walkEdgeCount_smul_digraphIncidence hG (Fin.succ_ne_zero m) (w m) i.succ]
    simp only [Fin.succ_ne_zero, ↓reduceIte, Fin.succ_inj]
    split_ifs <;> ring
  simp only [hinner, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  by_cases hi : IsUnit (S i).det
  · have hne : (S i).det ≠ 0 := isUnit_iff_ne_zero.mp hi
    simp [hne]
  · have heq : (S i).det = 0 := not_ne_iff.mp (isUnit_iff_ne_zero.not.mp hi)
    simp [heq, neg_smul]

/-- **Dual feasibility of Algorithm 1 initialization (lines 557–564)**: for any loopless digraph
`G`, positive weights `∀ i, 0 < k i`, positive-semidefinite sample matrices
`∀ i, (S i).PosSemidef`, root-to-vertex walks `w`, and `0 < ε`, `alg1Init G S w ε` satisfies
`dagDualFeasible G k S`. -/
theorem dagDualFeasible_alg1Init {p n : ℕ} {G : Digraph (Fin (n + 1))}
    (hG : G.IsLoopless) {k : Fin n → ℝ} (hk : ∀ i, 0 < k i)
    {S : Fin n → Matrix (Fin p) (Fin p) ℝ} (hS : ∀ i, (S i).PosSemidef)
    (w : ∀ i : Fin n, TauCeti.ArrowWalk G.AdjHom 0 i.succ) {ε : ℝ} (hε : 0 < ε) :
    dagDualFeasible G k S (alg1Init G S w ε) := by
  classical
  rw [dagDualFeasible_iff]
  refine ⟨fun e ↦ ?_, fun i ↦ ?_⟩
  · rw [alg1Init_apply]
    refine Matrix.PosSemidef.one.smul (Finset.sum_nonneg fun m _ ↦ ?_)
    by_cases hm : (S m).det = 0
    · simp only [hm, ↓reduceIte]
      exact mul_nonneg (Nat.cast_nonneg _) hε.le
    · simp [hm]
  · rw [sum_digraphIncidence_smul_alg1Init hG S w ε i]
    by_cases hi : IsUnit (S i).det
    · simp only [hi, ↓reduceIte, sub_zero]
      have hSi_pd : (S i).PosDef := (posSemidef_isUnit_det_iff_posDef (hS i)).mp hi
      exact hSi_pd.smul (hk i)
    · simp only [hi, ↓reduceIte, neg_smul, sub_neg_eq_add]
      rw [add_comm]
      exact (Matrix.PosDef.one.smul hε).add_posSemidef ((hS i).smul (hk i).le)

end Alg1Init

end PathInitialization

/-! ### 2. Dual Block Coordinate Ascent Reduction & Edge Updates (Lines 461–576) -/

section BlockCoordinateAscent

/-- Edge-residual matrix (, equation `(9)`): at arc `e : G.arcSet` and
non-root vertex `i : Fin n`,
`S i - (1 / k i) • ∑ e' ∈ Finset.univ.erase e, digraphIncidence G i.succ e' • Y e'`. -/
def dagEdgeResidual {p n : ℕ} (G : Digraph (Fin (n + 1))) (k : Fin n → ℝ)
    (S : Fin n → Matrix (Fin p) (Fin p) ℝ) (Y : G.arcSet → Matrix (Fin p) (Fin p) ℝ)
    (e : G.arcSet) (i : Fin n) : Matrix (Fin p) (Fin p) ℝ :=
  S i - (1 / k i) • ∑ e' ∈ Finset.univ.erase e, digraphIncidence G i.succ e' • Y e'

/-- Definitional unfolding of `dagEdgeResidual`. -/
theorem dagEdgeResidual_def {p n : ℕ} (G : Digraph (Fin (n + 1))) (k : Fin n → ℝ)
    (S : Fin n → Matrix (Fin p) (Fin p) ℝ) (Y : G.arcSet → Matrix (Fin p) (Fin p) ℝ)
    (e : G.arcSet) (i : Fin n) :
    dagEdgeResidual G k S Y e i =
      S i - (1 / k i) • ∑ e' ∈ Finset.univ.erase e, digraphIncidence G i.succ e' • Y e' :=
  (rfl)

/-- Symmetry of `dagEdgeResidual` whenever `S i` and all arc matrices `Y e'` are symmetric. -/
theorem isSymm_dagEdgeResidual {p n : ℕ} {G : Digraph (Fin (n + 1))} {k : Fin n → ℝ}
    {S : Fin n → Matrix (Fin p) (Fin p) ℝ} {Y : G.arcSet → Matrix (Fin p) (Fin p) ℝ}
    (e : G.arcSet) {i : Fin n} (hSi : (S i).IsSymm) (hY : ∀ e' : G.arcSet, (Y e').IsSymm) :
    (dagEdgeResidual G k S Y e i).IsSymm := by
  rw [dagEdgeResidual_def]
  refine hSi.sub (Matrix.IsSymm.smul ?_ _)
  rw [Matrix.IsSymm, Matrix.transpose_sum]
  refine Finset.sum_congr rfl fun e' _ ↦ ?_
  rw [Matrix.transpose_smul, (hY e').eq]

private lemma isSymm_dagEdgeResidual_of_dagDualFeasible {p n : ℕ} {G : Digraph (Fin (n + 1))}
    {k : Fin n → ℝ} {S : Fin n → Matrix (Fin p) (Fin p) ℝ}
    {Y : G.arcSet → Matrix (Fin p) (Fin p) ℝ} (hY : dagDualFeasible G k S Y)
    (e : G.arcSet) {i : Fin n} (hSi : (S i).IsSymm) :
    (dagEdgeResidual G k S Y e i).IsSymm :=
  isSymm_dagEdgeResidual e hSi
    fun e' ↦ Matrix.isHermitian_iff_isSymm.mp ((dagDualFeasible_iff.mp hY).1 e').isHermitian

private lemma sub_inv_smul_sum_update_eq {p n : ℕ} (G : Digraph (Fin (n + 1))) (k : Fin n → ℝ)
    (S : Fin n → Matrix (Fin p) (Fin p) ℝ) (Y : G.arcSet → Matrix (Fin p) (Fin p) ℝ)
    (e : G.arcSet) (Ye : Matrix (Fin p) (Fin p) ℝ) (m : Fin n) :
    S m - (1 / k m) • ∑ e' : G.arcSet, digraphIncidence G m.succ e' • Function.update Y e Ye e' =
      dagEdgeResidual G k S Y e m - (1 / k m) • (digraphIncidence G m.succ e • Ye) := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e), Function.update_self]
  have herase :
      ∑ e' ∈ Finset.univ.erase e,
          digraphIncidence G m.succ e' • Function.update Y e Ye e' =
        ∑ e' ∈ Finset.univ.erase e, digraphIncidence G m.succ e' • Y e' :=
    Finset.sum_congr rfl fun e' he' ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase he')]
  rw [herase, dagEdgeResidual_def, smul_add, sub_add_eq_sub_sub, sub_right_comm]

private lemma sub_inv_smul_sum_self_eq {p n : ℕ} (G : Digraph (Fin (n + 1))) (k : Fin n → ℝ)
    (S : Fin n → Matrix (Fin p) (Fin p) ℝ) (Y : G.arcSet → Matrix (Fin p) (Fin p) ℝ)
    (e : G.arcSet) (m : Fin n) :
    S m - (1 / k m) • ∑ e' : G.arcSet, digraphIncidence G m.succ e' • Y e' =
      dagEdgeResidual G k S Y e m - (1 / k m) • (digraphIncidence G m.succ e • Y e) := by
  simpa only [Function.update_eq_self] using sub_inv_smul_sum_update_eq G k S Y e (Y e) m

private lemma sum_digraphIncidence_update_eq_of_zero {p n : ℕ} {G : Digraph (Fin (n + 1))}
    (Y : G.arcSet → Matrix (Fin p) (Fin p) ℝ) {v : Fin (n + 1)} {e : G.arcSet}
    (hv : digraphIncidence G v e = 0) (Ye : Matrix (Fin p) (Fin p) ℝ) :
    ∑ e' : G.arcSet, digraphIncidence G v e' • Function.update Y e Ye e' =
      ∑ e' : G.arcSet, digraphIncidence G v e' • Y e' := by
  refine Finset.sum_congr rfl fun e' _ ↦ ?_
  by_cases he' : e' = e
  · subst he'; simp [hv]
  · rw [Function.update_of_ne he']

/-- For an interior arc `e = (i.succ, j.succ)` in a loopless digraph `G` with `∀ m, 0 < k m` and a
dual-feasible current iterate `Y`, updating `Y` at `e` to `Ye` preserves `dagDualFeasible` if and
only if `Ye` is feasible for the interior-edge subproblem (, `(10)`) with
residual matrices `A = dagEdgeResidual G k S Y e i` and `B = dagEdgeResidual G k S Y e j`. -/
theorem dagDualFeasible_update_interior_iff {p n : ℕ} {G : Digraph (Fin (n + 1))}
    (hG : G.IsLoopless) {k : Fin n → ℝ} (hk : ∀ m, 0 < k m)
    {S : Fin n → Matrix (Fin p) (Fin p) ℝ}
    {Y : G.arcSet → Matrix (Fin p) (Fin p) ℝ} (hY : dagDualFeasible G k S Y)
    {e : G.arcSet} {i j : Fin n} (he₁ : e.1.1 = i.succ) (he₂ : e.1.2 = j.succ)
    (Ye : Matrix (Fin p) (Fin p) ℝ) :
    dagDualFeasible G k S (Function.update Y e Ye) ↔
      subproblemOneFeasible (k i) (k j)
        (dagEdgeResidual G k S Y e i) (dagEdgeResidual G k S Y e j) Ye := by
  have hY_scaled := (dagDualFeasible_iff_scaled hk).mp hY
  have hinc_i : digraphIncidence G i.succ e = 1 :=
    he₁ ▸ digraphIncidence_fst_of_isLoopless hG e
  have hinc_j : digraphIncidence G j.succ e = -1 :=
    he₂ ▸ digraphIncidence_snd_of_isLoopless hG e
  rw [dagDualFeasible_iff_scaled hk, subproblemOneFeasible_iff_scaled (hk i) (hk j)]
  constructor
  · rintro ⟨hpsd, hpd⟩
    have hi := hpd i
    have hj := hpd j
    rw [sub_inv_smul_sum_update_eq, hinc_i, one_smul] at hi
    rw [sub_inv_smul_sum_update_eq, hinc_j, neg_one_smul, smul_neg, sub_neg_eq_add] at hj
    exact ⟨by simpa using hpsd e, hi, hj⟩
  · rintro ⟨hYe_psd, hA_pd, hB_pd⟩
    refine ⟨fun e' ↦ ?_, fun m ↦ ?_⟩
    · by_cases he' : e' = e
      · subst he'; simpa using hYe_psd
      · rw [Function.update_of_ne he']; exact (dagDualFeasible_iff.mp hY).1 e'
    · by_cases hmi : m = i
      · subst hmi; rwa [sub_inv_smul_sum_update_eq, hinc_i, one_smul]
      · by_cases hmj : m = j
        · subst hmj
          rwa [sub_inv_smul_sum_update_eq, hinc_j, neg_one_smul, smul_neg, sub_neg_eq_add]
        · have hinc_m : digraphIncidence G m.succ e = 0 :=
            digraphIncidence_of_ne G
              (fun h ↦ hmi (Fin.succ_inj.mp (h.trans he₁)))
              (fun h ↦ hmj (Fin.succ_inj.mp (h.trans he₂)))
          rw [sum_digraphIncidence_update_eq_of_zero Y hinc_m Ye]
          exact hY_scaled.2 m

/-- For an interior arc `e = (i.succ, j.succ)` in a loopless digraph `G`, changing `Y` at `e` to
`Ye` changes `dagDualObj` by the exact change in `subproblemOneObj` (`(10)`). -/
theorem dagDualObj_update_interior_sub {p n : ℕ} {G : Digraph (Fin (n + 1))}
    (hG : G.IsLoopless) (Γ : Matrix (Fin p) (Fin p) ℝ) (k : Fin n → ℝ)
    (S : Fin n → Matrix (Fin p) (Fin p) ℝ) (Y : G.arcSet → Matrix (Fin p) (Fin p) ℝ)
    {e : G.arcSet} {i j : Fin n} (he₁ : e.1.1 = i.succ) (he₂ : e.1.2 = j.succ)
    (Ye : Matrix (Fin p) (Fin p) ℝ) :
    dagDualObj G Γ k S (Function.update Y e Ye) - dagDualObj G Γ k S Y =
      subproblemOneObj (k i) (k j)
          (dagEdgeResidual G k S Y e i) (dagEdgeResidual G k S Y e j) Ye -
        subproblemOneObj (k i) (k j)
          (dagEdgeResidual G k S Y e i) (dagEdgeResidual G k S Y e j) (Y e) := by
  have hij : i ≠ j := fun h ↦ hG.ne_of_adj e.2 (by rw [he₁, he₂, h])
  have hinc_0 : digraphIncidence G 0 e = 0 :=
    digraphIncidence_of_ne G
      (he₁ ▸ (Fin.succ_ne_zero i).symm) (he₂ ▸ (Fin.succ_ne_zero j).symm)
  have hinc_i : digraphIncidence G i.succ e = 1 :=
    he₁ ▸ digraphIncidence_fst_of_isLoopless hG e
  have hinc_j : digraphIncidence G j.succ e = -1 :=
    he₂ ▸ digraphIncidence_snd_of_isLoopless hG e
  have hroot_eq :
      ∑ e' : G.arcSet, (digraphIncidence G 0 e' • Function.update Y e Ye e' * Γ⁻¹).trace =
        ∑ e' : G.arcSet, (digraphIncidence G 0 e' • Y e' * Γ⁻¹).trace := by
    refine Finset.sum_congr rfl fun e' _ ↦ ?_
    by_cases he' : e' = e
    · subst he'; simp [hinc_0]
    · rw [Function.update_of_ne he']
  let term : (G.arcSet → Matrix (Fin p) (Fin p) ℝ) → Fin n → ℝ :=
    fun Y' m ↦ k m * (Real.log (S m - (1 / k m) •
      ∑ e' : G.arcSet, digraphIncidence G m.succ e' • Y' e').det + (p : ℝ))
  let diff : Fin n → ℝ := fun m ↦ term (Function.update Y e Ye) m - term Y m
  have hsum_diff : ∑ m : Fin n, diff m = diff i + diff j := by
    rw [← Finset.sum_pair hij]
    refine (Finset.sum_subset (Finset.subset_univ _) fun m _ hm ↦ ?_).symm
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
    have hinc_m : digraphIncidence G m.succ e = 0 :=
      digraphIncidence_of_ne G
        (fun h ↦ hm.1 (Fin.succ_inj.mp (h.trans he₁)))
        (fun h ↦ hm.2 (Fin.succ_inj.mp (h.trans he₂)))
    dsimp only [diff, term]
    rw [sum_digraphIncidence_update_eq_of_zero Y hinc_m Ye, sub_self]
  have hterm_i :
      diff i =
        k i * Real.log (dagEdgeResidual G k S Y e i - (1 / k i) • Ye).det -
          k i * Real.log (dagEdgeResidual G k S Y e i - (1 / k i) • Y e).det := by
    dsimp only [diff, term]
    rw [sub_inv_smul_sum_update_eq, sub_inv_smul_sum_self_eq G k S Y e i, hinc_i,
      one_smul, one_smul]
    ring
  have hterm_j :
      diff j =
        k j * Real.log (dagEdgeResidual G k S Y e j + (1 / k j) • Ye).det -
          k j * Real.log (dagEdgeResidual G k S Y e j + (1 / k j) • Y e).det := by
    dsimp only [diff, term]
    rw [sub_inv_smul_sum_update_eq, sub_inv_smul_sum_self_eq G k S Y e j, hinc_j,
      neg_one_smul, neg_one_smul, smul_neg, smul_neg, sub_neg_eq_add, sub_neg_eq_add]
    ring
  rw [dagDualObj_def, dagDualObj_def, hroot_eq]
  have hcancel :
      (-(∑ e' : G.arcSet, (digraphIncidence G 0 e' • Y e' * Γ⁻¹).trace) +
          ∑ m : Fin n, term (Function.update Y e Ye) m) -
        (-(∑ e' : G.arcSet, (digraphIncidence G 0 e' • Y e' * Γ⁻¹).trace) +
          ∑ m : Fin n, term Y m) =
        ∑ m : Fin n, diff m := by
    dsimp only [diff]
    rw [Finset.sum_sub_distrib]
    ring
  rw [hcancel, hsum_diff, hterm_i, hterm_j, subproblemOneObj_def, subproblemOneObj_def]
  ring

/-- Algorithm 1 interior-edge update (lines 572–575) preserves dual feasibility
`dagDualFeasible`. -/
theorem dagDualFeasible_update_subproblemOneSol {p n : ℕ} {G : Digraph (Fin (n + 1))}
    (hG : G.IsLoopless) {k : Fin n → ℝ} (hk : ∀ m, 0 < k m)
    {S : Fin n → Matrix (Fin p) (Fin p) ℝ} (hS : ∀ m, (S m).IsSymm)
    {Y : G.arcSet → Matrix (Fin p) (Fin p) ℝ} (hY : dagDualFeasible G k S Y)
    {e : G.arcSet} {i j : Fin n} (he₁ : e.1.1 = i.succ) (he₂ : e.1.2 = j.succ) :
    dagDualFeasible G k S
      (Function.update Y e
        (subproblemOneSol (k i) (k j)
          (dagEdgeResidual G k S Y e i) (dagEdgeResidual G k S Y e j))) := by
  have hA := isSymm_dagEdgeResidual_of_dagDualFeasible hY e (hS i)
  have hB := isSymm_dagEdgeResidual_of_dagDualFeasible hY e (hS j)
  have hYe_feas :=
    (dagDualFeasible_update_interior_iff hG hk hY he₁ he₂ (Y e)).mp (by simpa using hY)
  rw [dagDualFeasible_update_interior_iff hG hk hY he₁ he₂]
  exact subproblemOneSol_feasible (hk i) (hk j) hA hB ⟨Y e, hYe_feas⟩

/-- Global block-coordinate optimality of `subproblemOneSol` along an interior arc
`e = (i.succ, j.succ)`: maximizes `Ye ↦ dagDualObj G Γ k S (Function.update Y e Ye)` over all
`Ye` such that `dagDualFeasible G k S (Function.update Y e Ye)`. -/
theorem isMaxOn_dagDualObj_update_subproblemOneSol {p n : ℕ} {G : Digraph (Fin (n + 1))}
    (hG : G.IsLoopless) (Γ : Matrix (Fin p) (Fin p) ℝ)
    {k : Fin n → ℝ} (hk : ∀ m, 0 < k m)
    {S : Fin n → Matrix (Fin p) (Fin p) ℝ} (hS : ∀ m, (S m).IsSymm)
    {Y : G.arcSet → Matrix (Fin p) (Fin p) ℝ} (hY : dagDualFeasible G k S Y)
    {e : G.arcSet} {i j : Fin n} (he₁ : e.1.1 = i.succ) (he₂ : e.1.2 = j.succ) :
    IsMaxOn (fun Ye ↦ dagDualObj G Γ k S (Function.update Y e Ye))
      {Ye | dagDualFeasible G k S (Function.update Y e Ye)}
      (subproblemOneSol (k i) (k j)
        (dagEdgeResidual G k S Y e i) (dagEdgeResidual G k S Y e j)) := by
  have hA := isSymm_dagEdgeResidual_of_dagDualFeasible hY e (hS i)
  have hB := isSymm_dagEdgeResidual_of_dagDualFeasible hY e (hS j)
  have hYe_feas :=
    (dagDualFeasible_update_interior_iff hG hk hY he₁ he₂ (Y e)).mp (by simpa using hY)
  have hmax := subproblemOneSol_isMaxOn (hk i) (hk j) hA hB ⟨Y e, hYe_feas⟩
  intro Ye hYe
  have hle :
      subproblemOneObj (k i) (k j)
          (dagEdgeResidual G k S Y e i) (dagEdgeResidual G k S Y e j) Ye ≤
        subproblemOneObj (k i) (k j)
          (dagEdgeResidual G k S Y e i) (dagEdgeResidual G k S Y e j)
          (subproblemOneSol (k i) (k j)
            (dagEdgeResidual G k S Y e i) (dagEdgeResidual G k S Y e j)) :=
    hmax ((dagDualFeasible_update_interior_iff hG hk hY he₁ he₂ Ye).mp hYe)
  have hsub1 := dagDualObj_update_interior_sub hG Γ k S Y he₁ he₂ Ye
  have hsub2 := dagDualObj_update_interior_sub hG Γ k S Y he₁ he₂
    (subproblemOneSol (k i) (k j)
      (dagEdgeResidual G k S Y e i) (dagEdgeResidual G k S Y e j))
  change dagDualObj G Γ k S (Function.update Y e Ye) ≤
    dagDualObj G Γ k S
      (Function.update Y e
        (subproblemOneSol (k i) (k j)
          (dagEdgeResidual G k S Y e i) (dagEdgeResidual G k S Y e j)))
  linarith

/-- Monotonicity of `dagDualObj` under the Algorithm 1 interior-edge update (lines 572–575). -/
theorem dagDualObj_le_update_subproblemOneSol {p n : ℕ} {G : Digraph (Fin (n + 1))}
    (hG : G.IsLoopless) (Γ : Matrix (Fin p) (Fin p) ℝ)
    {k : Fin n → ℝ} (hk : ∀ m, 0 < k m)
    {S : Fin n → Matrix (Fin p) (Fin p) ℝ} (hS : ∀ m, (S m).IsSymm)
    {Y : G.arcSet → Matrix (Fin p) (Fin p) ℝ} (hY : dagDualFeasible G k S Y)
    {e : G.arcSet} {i j : Fin n} (he₁ : e.1.1 = i.succ) (he₂ : e.1.2 = j.succ) :
    dagDualObj G Γ k S Y ≤
      dagDualObj G Γ k S
        (Function.update Y e
          (subproblemOneSol (k i) (k j)
            (dagEdgeResidual G k S Y e i) (dagEdgeResidual G k S Y e j))) := by
  have hmax := isMaxOn_dagDualObj_update_subproblemOneSol hG Γ hk hS hY he₁ he₂
  have hY_mem : dagDualFeasible G k S (Function.update Y e (Y e)) := by
    simpa only [Function.update_eq_self] using hY
  have hle :
      dagDualObj G Γ k S (Function.update Y e (Y e)) ≤
        dagDualObj G Γ k S
          (Function.update Y e
            (subproblemOneSol (k i) (k j)
              (dagEdgeResidual G k S Y e i) (dagEdgeResidual G k S Y e j))) :=
    hmax hY_mem
  simpa only [Function.update_eq_self] using hle

/-- For a root-incident arc `e = (0, j.succ)` in a rooted DAG `G` with `∀ m, 0 < k m` and a
dual-feasible current iterate `Y`, updating `Y` at `e` to `Ye` preserves `dagDualFeasible` if and
only if `Ye` is feasible for the root-incident subproblem (, `(11)`)
with residual matrix `B = dagEdgeResidual G k S Y e j`. -/
theorem dagDualFeasible_update_root_iff {p n : ℕ} {G : Digraph (Fin (n + 1))}
    (hG : IsRootedDag G) {k : Fin n → ℝ} (hk : ∀ m, 0 < k m)
    {S : Fin n → Matrix (Fin p) (Fin p) ℝ}
    {Y : G.arcSet → Matrix (Fin p) (Fin p) ℝ} (hY : dagDualFeasible G k S Y)
    {e : G.arcSet} {j : Fin n} (he₁ : e.1.1 = 0) (he₂ : e.1.2 = j.succ)
    (Ye : Matrix (Fin p) (Fin p) ℝ) :
    dagDualFeasible G k S (Function.update Y e Ye) ↔
      subproblemTwoFeasible (k j) (dagEdgeResidual G k S Y e j) Ye := by
  have hY_scaled := (dagDualFeasible_iff_scaled hk).mp hY
  have hinc_j : digraphIncidence G j.succ e = -1 :=
    he₂ ▸ digraphIncidence_snd_of_isLoopless hG.isLoopless e
  rw [dagDualFeasible_iff_scaled hk, subproblemTwoFeasible_iff_scaled (hk j)]
  constructor
  · rintro ⟨hpsd, hpd⟩
    have hj := hpd j
    rw [sub_inv_smul_sum_update_eq, hinc_j, neg_one_smul, smul_neg, sub_neg_eq_add] at hj
    exact ⟨by simpa using hpsd e, hj⟩
  · rintro ⟨hYe_psd, hB_pd⟩
    refine ⟨fun e' ↦ ?_, fun m ↦ ?_⟩
    · by_cases he' : e' = e
      · subst he'; simpa using hYe_psd
      · rw [Function.update_of_ne he']; exact (dagDualFeasible_iff.mp hY).1 e'
    · by_cases hmj : m = j
      · subst hmj
        rwa [sub_inv_smul_sum_update_eq, hinc_j, neg_one_smul, smul_neg, sub_neg_eq_add]
      · have hinc_m : digraphIncidence G m.succ e = 0 :=
          digraphIncidence_of_ne G
            (he₁ ▸ Fin.succ_ne_zero m)
            (fun h ↦ hmj (Fin.succ_inj.mp (h.trans he₂)))
        rw [sum_digraphIncidence_update_eq_of_zero Y hinc_m Ye]
        exact hY_scaled.2 m

/-- For a root-incident arc `e = (0, j.succ)` in a rooted DAG `G`, changing `Y` at `e` to `Ye`
changes `dagDualObj` by the exact change in `subproblemTwoObj` (`(11)`). -/
theorem dagDualObj_update_root_sub {p n : ℕ} {G : Digraph (Fin (n + 1))}
    (hG : IsRootedDag G) (Γ : Matrix (Fin p) (Fin p) ℝ) (k : Fin n → ℝ)
    (S : Fin n → Matrix (Fin p) (Fin p) ℝ) (Y : G.arcSet → Matrix (Fin p) (Fin p) ℝ)
    {e : G.arcSet} {j : Fin n} (he₁ : e.1.1 = 0) (he₂ : e.1.2 = j.succ)
    (Ye : Matrix (Fin p) (Fin p) ℝ) :
    dagDualObj G Γ k S (Function.update Y e Ye) - dagDualObj G Γ k S Y =
      subproblemTwoObj Γ (k j) (dagEdgeResidual G k S Y e j) Ye -
        subproblemTwoObj Γ (k j) (dagEdgeResidual G k S Y e j) (Y e) := by
  have hinc_0 : digraphIncidence G 0 e = 1 :=
    he₁ ▸ digraphIncidence_fst_of_isLoopless hG.isLoopless e
  have hinc_j : digraphIncidence G j.succ e = -1 :=
    he₂ ▸ digraphIncidence_snd_of_isLoopless hG.isLoopless e
  have hroot_diff :
      (∑ e' : G.arcSet, (digraphIncidence G 0 e' • Function.update Y e Ye e' * Γ⁻¹).trace) -
        (∑ e' : G.arcSet, (digraphIncidence G 0 e' • Y e' * Γ⁻¹).trace) =
        (Ye * Γ⁻¹).trace - (Y e * Γ⁻¹).trace := by
    rw [← Finset.sum_sub_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ e)]
    have herase :
        ∑ e' ∈ Finset.univ.erase e,
          ((digraphIncidence G 0 e' • Function.update Y e Ye e' * Γ⁻¹).trace -
            (digraphIncidence G 0 e' • Y e' * Γ⁻¹).trace) = 0 :=
      Finset.sum_eq_zero fun e' he' ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase he'), sub_self]
    rw [herase, add_zero, Function.update_self, hinc_0, one_smul, one_smul]
  let term : (G.arcSet → Matrix (Fin p) (Fin p) ℝ) → Fin n → ℝ :=
    fun Y' m ↦ k m * (Real.log (S m - (1 / k m) •
      ∑ e' : G.arcSet, digraphIncidence G m.succ e' • Y' e').det + (p : ℝ))
  have hsum_diff :
      ∑ m : Fin n, (term (Function.update Y e Ye) m - term Y m) =
        term (Function.update Y e Ye) j - term Y j := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    have herase :
        ∑ m ∈ Finset.univ.erase j, (term (Function.update Y e Ye) m - term Y m) = 0 := by
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      have hmj : m ≠ j := Finset.ne_of_mem_erase hm
      have hinc_m : digraphIncidence G m.succ e = 0 :=
        digraphIncidence_of_ne G
          (he₁ ▸ Fin.succ_ne_zero m)
          (fun h ↦ hmj (Fin.succ_inj.mp (h.trans he₂)))
      dsimp only [term]
      rw [sum_digraphIncidence_update_eq_of_zero Y hinc_m Ye, sub_self]
    rw [herase, add_zero]
  have hterm_j :
      term (Function.update Y e Ye) j - term Y j =
        k j * Real.log (dagEdgeResidual G k S Y e j + (1 / k j) • Ye).det -
          k j * Real.log (dagEdgeResidual G k S Y e j + (1 / k j) • Y e).det := by
    dsimp only [term]
    rw [sub_inv_smul_sum_update_eq, sub_inv_smul_sum_self_eq G k S Y e j, hinc_j,
      neg_one_smul, neg_one_smul, smul_neg, smul_neg, sub_neg_eq_add, sub_neg_eq_add]
    ring
  rw [dagDualObj_def, dagDualObj_def]
  have hrearrange :
      (-(∑ e' : G.arcSet, (digraphIncidence G 0 e' • Function.update Y e Ye e' * Γ⁻¹).trace) +
          ∑ m : Fin n, term (Function.update Y e Ye) m) -
        (-(∑ e' : G.arcSet, (digraphIncidence G 0 e' • Y e' * Γ⁻¹).trace) +
          ∑ m : Fin n, term Y m) =
        -((∑ e' : G.arcSet, (digraphIncidence G 0 e' • Function.update Y e Ye e' * Γ⁻¹).trace) -
            (∑ e' : G.arcSet, (digraphIncidence G 0 e' • Y e' * Γ⁻¹).trace)) +
          ∑ m : Fin n, (term (Function.update Y e Ye) m - term Y m) := by
    rw [Finset.sum_sub_distrib]
    ring
  rw [hrearrange, hroot_diff, hsum_diff, hterm_j, subproblemTwoObj_def, subproblemTwoObj_def]
  ring

/-- Algorithm 1 root-incident edge update (lines 567–571) preserves dual feasibility
`dagDualFeasible`. -/
theorem dagDualFeasible_update_subproblemTwoSol {p n : ℕ} {G : Digraph (Fin (n + 1))}
    (hG : IsRootedDag G) {Γ : Matrix (Fin p) (Fin p) ℝ} (hΓ : Γ.PosDef)
    {k : Fin n → ℝ} (hk : ∀ m, 0 < k m)
    {S : Fin n → Matrix (Fin p) (Fin p) ℝ} (hS : ∀ m, (S m).IsSymm)
    {Y : G.arcSet → Matrix (Fin p) (Fin p) ℝ} (hY : dagDualFeasible G k S Y)
    {e : G.arcSet} {j : Fin n} (he₁ : e.1.1 = 0) (he₂ : e.1.2 = j.succ) :
    dagDualFeasible G k S
      (Function.update Y e
        (subproblemTwoSol Γ (k j) (dagEdgeResidual G k S Y e j))) := by
  have hB := isSymm_dagEdgeResidual_of_dagDualFeasible hY e (hS j)
  rw [dagDualFeasible_update_root_iff hG hk hY he₁ he₂]
  exact subproblemTwoSol_feasible hΓ (hk j) hB

/-- Global block-coordinate optimality of `subproblemTwoSol` along a root-incident arc
`e = (0, j.succ)`: maximizes `Ye ↦ dagDualObj G Γ k S (Function.update Y e Ye)` over all `Ye`
such that `dagDualFeasible G k S (Function.update Y e Ye)`. -/
theorem isMaxOn_dagDualObj_update_subproblemTwoSol {p n : ℕ} {G : Digraph (Fin (n + 1))}
    (hG : IsRootedDag G) {Γ : Matrix (Fin p) (Fin p) ℝ} (hΓ : Γ.PosDef)
    {k : Fin n → ℝ} (hk : ∀ m, 0 < k m)
    {S : Fin n → Matrix (Fin p) (Fin p) ℝ} (hS : ∀ m, (S m).IsSymm)
    {Y : G.arcSet → Matrix (Fin p) (Fin p) ℝ} (hY : dagDualFeasible G k S Y)
    {e : G.arcSet} {j : Fin n} (he₁ : e.1.1 = 0) (he₂ : e.1.2 = j.succ) :
    IsMaxOn (fun Ye ↦ dagDualObj G Γ k S (Function.update Y e Ye))
      {Ye | dagDualFeasible G k S (Function.update Y e Ye)}
      (subproblemTwoSol Γ (k j) (dagEdgeResidual G k S Y e j)) := by
  have hB := isSymm_dagEdgeResidual_of_dagDualFeasible hY e (hS j)
  have hmax := subproblemTwoSol_isMaxOn hΓ (hk j) hB
  intro Ye hYe
  have hle :
      subproblemTwoObj Γ (k j) (dagEdgeResidual G k S Y e j) Ye ≤
        subproblemTwoObj Γ (k j) (dagEdgeResidual G k S Y e j)
          (subproblemTwoSol Γ (k j) (dagEdgeResidual G k S Y e j)) :=
    hmax ((dagDualFeasible_update_root_iff hG hk hY he₁ he₂ Ye).mp hYe)
  have hsub1 := dagDualObj_update_root_sub hG Γ k S Y he₁ he₂ Ye
  have hsub2 := dagDualObj_update_root_sub hG Γ k S Y he₁ he₂
    (subproblemTwoSol Γ (k j) (dagEdgeResidual G k S Y e j))
  change dagDualObj G Γ k S (Function.update Y e Ye) ≤
    dagDualObj G Γ k S
      (Function.update Y e
        (subproblemTwoSol Γ (k j) (dagEdgeResidual G k S Y e j)))
  linarith

/-- Monotonicity of `dagDualObj` under the Algorithm 1 root-incident edge update
(lines 567–571). -/
theorem dagDualObj_le_update_subproblemTwoSol {p n : ℕ} {G : Digraph (Fin (n + 1))}
    (hG : IsRootedDag G) {Γ : Matrix (Fin p) (Fin p) ℝ} (hΓ : Γ.PosDef)
    {k : Fin n → ℝ} (hk : ∀ m, 0 < k m)
    {S : Fin n → Matrix (Fin p) (Fin p) ℝ} (hS : ∀ m, (S m).IsSymm)
    {Y : G.arcSet → Matrix (Fin p) (Fin p) ℝ} (hY : dagDualFeasible G k S Y)
    {e : G.arcSet} {j : Fin n} (he₁ : e.1.1 = 0) (he₂ : e.1.2 = j.succ) :
    dagDualObj G Γ k S Y ≤
      dagDualObj G Γ k S
        (Function.update Y e
          (subproblemTwoSol Γ (k j) (dagEdgeResidual G k S Y e j))) := by
  have hmax := isMaxOn_dagDualObj_update_subproblemTwoSol hG hΓ hk hS hY he₁ he₂
  have hY_mem : dagDualFeasible G k S (Function.update Y e (Y e)) := by
    simpa only [Function.update_eq_self] using hY
  have hle :
      dagDualObj G Γ k S (Function.update Y e (Y e)) ≤
        dagDualObj G Γ k S
          (Function.update Y e
            (subproblemTwoSol Γ (k j) (dagEdgeResidual G k S Y e j))) :=
    hmax hY_mem
  simpa only [Function.update_eq_self] using hle

end BlockCoordinateAscent

/-! ### 3. Algorithm 1 Step, Sweep, Iteration, and Fixed-Point Global Optimality -/

section Algorithm1

/-- Single-arc coordinate update of Algorithm 1 (lines 567–575): updates `Y` at `e` using
`subproblemTwoSol` (`(11)`) when `e = (0, j.succ)`, `subproblemOneSol` (`(10)`) when
`e = (i.succ, j.succ)`, and leaves `Y` unchanged when `e.1.2 = 0` (unreachable in a rooted DAG).
-/
def alg1EdgeStep {p n : ℕ} (G : Digraph (Fin (n + 1))) (Γ : Matrix (Fin p) (Fin p) ℝ)
    (k : Fin n → ℝ) (S : Fin n → Matrix (Fin p) (Fin p) ℝ) (e : G.arcSet)
    (Y : G.arcSet → Matrix (Fin p) (Fin p) ℝ) : G.arcSet → Matrix (Fin p) (Fin p) ℝ :=
  Fin.cases
    (Fin.cases Y
      (fun j ↦ Function.update Y e (subproblemTwoSol Γ (k j) (dagEdgeResidual G k S Y e j)))
      e.1.2)
    (fun i ↦ Fin.cases Y
      (fun j ↦ Function.update Y e
        (subproblemOneSol (k i) (k j)
          (dagEdgeResidual G k S Y e i) (dagEdgeResidual G k S Y e j)))
      e.1.2)
    e.1.1

/-- Definitional unfolding of `alg1EdgeStep`. -/
theorem alg1EdgeStep_def {p n : ℕ} (G : Digraph (Fin (n + 1))) (Γ : Matrix (Fin p) (Fin p) ℝ)
    (k : Fin n → ℝ) (S : Fin n → Matrix (Fin p) (Fin p) ℝ) (e : G.arcSet)
    (Y : G.arcSet → Matrix (Fin p) (Fin p) ℝ) :
    alg1EdgeStep G Γ k S e Y =
      Fin.cases
        (Fin.cases Y
          (fun j ↦ Function.update Y e (subproblemTwoSol Γ (k j) (dagEdgeResidual G k S Y e j)))
          e.1.2)
        (fun i ↦ Fin.cases Y
          (fun j ↦ Function.update Y e
            (subproblemOneSol (k i) (k j)
              (dagEdgeResidual G k S Y e i) (dagEdgeResidual G k S Y e j)))
          e.1.2)
        e.1.1 :=
  (rfl)

/-- Evaluation of `alg1EdgeStep` on a root-incident arc `e = (0, j.succ)`. -/
theorem alg1EdgeStep_root {p n : ℕ} {G : Digraph (Fin (n + 1))} (Γ : Matrix (Fin p) (Fin p) ℝ)
    (k : Fin n → ℝ) (S : Fin n → Matrix (Fin p) (Fin p) ℝ) {e : G.arcSet} {j : Fin n}
    (he₁ : e.1.1 = 0) (he₂ : e.1.2 = j.succ)
    (Y : G.arcSet → Matrix (Fin p) (Fin p) ℝ) :
    alg1EdgeStep G Γ k S e Y =
      Function.update Y e (subproblemTwoSol Γ (k j) (dagEdgeResidual G k S Y e j)) := by
  rw [alg1EdgeStep_def, he₁, he₂]
  simp

/-- Evaluation of `alg1EdgeStep` on an interior arc `e = (i.succ, j.succ)`. -/
theorem alg1EdgeStep_interior {p n : ℕ} {G : Digraph (Fin (n + 1))}
    (Γ : Matrix (Fin p) (Fin p) ℝ) (k : Fin n → ℝ) (S : Fin n → Matrix (Fin p) (Fin p) ℝ)
    {e : G.arcSet} {i j : Fin n} (he₁ : e.1.1 = i.succ) (he₂ : e.1.2 = j.succ)
    (Y : G.arcSet → Matrix (Fin p) (Fin p) ℝ) :
    alg1EdgeStep G Γ k S e Y =
      Function.update Y e
        (subproblemOneSol (k i) (k j)
          (dagEdgeResidual G k S Y e i) (dagEdgeResidual G k S Y e j)) := by
  rw [alg1EdgeStep_def, he₁, he₂]
  simp

/-- `alg1EdgeStep` leaves every arc coordinate `e' ≠ e` unchanged. -/
theorem alg1EdgeStep_apply_of_ne {p n : ℕ} (G : Digraph (Fin (n + 1)))
    (Γ : Matrix (Fin p) (Fin p) ℝ) (k : Fin n → ℝ) (S : Fin n → Matrix (Fin p) (Fin p) ℝ)
    (Y : G.arcSet → Matrix (Fin p) (Fin p) ℝ) {e e' : G.arcSet} (hne : e' ≠ e) :
    alg1EdgeStep G Γ k S e Y e' = Y e' := by
  rcases Fin.eq_zero_or_eq_succ e.1.1 with he₁ | ⟨i, he₁⟩ <;>
    rcases Fin.eq_zero_or_eq_succ e.1.2 with he₂ | ⟨j, he₂⟩
  · rw [alg1EdgeStep_def, he₁, he₂]; simp
  · rw [alg1EdgeStep_root Γ k S he₁ he₂ Y, Function.update_of_ne hne]
  · rw [alg1EdgeStep_def, he₁, he₂]; simp
  · rw [alg1EdgeStep_interior Γ k S he₁ he₂ Y, Function.update_of_ne hne]

/-- Every Algorithm 1 single-edge step `alg1EdgeStep` preserves `dagDualFeasible`. -/
theorem dagDualFeasible_alg1EdgeStep {p n : ℕ} {G : Digraph (Fin (n + 1))}
    (hG : IsRootedDag G) {Γ : Matrix (Fin p) (Fin p) ℝ} (hΓ : Γ.PosDef)
    {k : Fin n → ℝ} (hk : ∀ m, 0 < k m)
    {S : Fin n → Matrix (Fin p) (Fin p) ℝ} (hS : ∀ m, (S m).IsSymm)
    {Y : G.arcSet → Matrix (Fin p) (Fin p) ℝ} (hY : dagDualFeasible G k S Y)
    (e : G.arcSet) :
    dagDualFeasible G k S (alg1EdgeStep G Γ k S e Y) := by
  rcases Fin.eq_zero_or_eq_succ e.1.2 with he₂ | ⟨j, he₂⟩
  · exact absurd (he₂ ▸ e.2) (hG.not_adj_zero e.1.1)
  · rcases Fin.eq_zero_or_eq_succ e.1.1 with he₁ | ⟨i, he₁⟩
    · rw [alg1EdgeStep_root Γ k S he₁ he₂ Y]
      exact dagDualFeasible_update_subproblemTwoSol hG hΓ hk hS hY he₁ he₂
    · rw [alg1EdgeStep_interior Γ k S he₁ he₂ Y]
      exact dagDualFeasible_update_subproblemOneSol hG.isLoopless hk hS hY he₁ he₂

/-- `alg1EdgeStep` maximizes `dagDualObj` (`(6)`) over all dual-feasible arc families agreeing
with `Y` on all arcs other than `e`. -/
theorem isMaxOn_dagDualObj_alg1EdgeStep {p n : ℕ} {G : Digraph (Fin (n + 1))}
    (hG : IsRootedDag G) {Γ : Matrix (Fin p) (Fin p) ℝ} (hΓ : Γ.PosDef)
    {k : Fin n → ℝ} (hk : ∀ m, 0 < k m)
    {S : Fin n → Matrix (Fin p) (Fin p) ℝ} (hS : ∀ m, (S m).IsSymm)
    {Y : G.arcSet → Matrix (Fin p) (Fin p) ℝ} (hY : dagDualFeasible G k S Y)
    (e : G.arcSet) :
    IsMaxOn (dagDualObj G Γ k S)
      {Y' | dagDualFeasible G k S Y' ∧ ∀ e' : G.arcSet, e' ≠ e → Y' e' = Y e'}
      (alg1EdgeStep G Γ k S e Y) := by
  intro Y' ⟨hY'_feas, hY'_off⟩
  have hY'_eq : Y' = Function.update Y e (Y' e) := by
    funext e'
    by_cases he' : e' = e
    · subst he'; simp
    · rw [Function.update_of_ne he', hY'_off e' he']
  rcases Fin.eq_zero_or_eq_succ e.1.2 with he₂ | ⟨j, he₂⟩
  · exact absurd (he₂ ▸ e.2) (hG.not_adj_zero e.1.1)
  · rcases Fin.eq_zero_or_eq_succ e.1.1 with he₁ | ⟨i, he₁⟩
    · rw [alg1EdgeStep_root Γ k S he₁ he₂ Y]
      have hmax := isMaxOn_dagDualObj_update_subproblemTwoSol hG hΓ hk hS hY he₁ he₂
      have hmem : dagDualFeasible G k S (Function.update Y e (Y' e)) := hY'_eq ▸ hY'_feas
      change dagDualObj G Γ k S Y' ≤ dagDualObj G Γ k S _
      conv_lhs => rw [hY'_eq]
      exact hmax hmem
    · rw [alg1EdgeStep_interior Γ k S he₁ he₂ Y]
      have hmax := isMaxOn_dagDualObj_update_subproblemOneSol hG.isLoopless Γ hk hS hY he₁ he₂
      have hmem : dagDualFeasible G k S (Function.update Y e (Y' e)) := hY'_eq ▸ hY'_feas
      change dagDualObj G Γ k S Y' ≤ dagDualObj G Γ k S _
      conv_lhs => rw [hY'_eq]
      exact hmax hmem

/-- Every Algorithm 1 single-edge step non-strictly increases the dual objective `dagDualObj`. -/
theorem dagDualObj_le_alg1EdgeStep {p n : ℕ} {G : Digraph (Fin (n + 1))}
    (hG : IsRootedDag G) {Γ : Matrix (Fin p) (Fin p) ℝ} (hΓ : Γ.PosDef)
    {k : Fin n → ℝ} (hk : ∀ m, 0 < k m)
    {S : Fin n → Matrix (Fin p) (Fin p) ℝ} (hS : ∀ m, (S m).IsSymm)
    {Y : G.arcSet → Matrix (Fin p) (Fin p) ℝ} (hY : dagDualFeasible G k S Y)
    (e : G.arcSet) :
    dagDualObj G Γ k S Y ≤ dagDualObj G Γ k S (alg1EdgeStep G Γ k S e Y) :=
  isMaxOn_dagDualObj_alg1EdgeStep hG hΓ hk hS hY e ⟨hY, fun _ _ ↦ rfl⟩

/-- **Strict coordinate stationarity**: if `alg1EdgeStep G Γ k S e Y` produces no strict increase
in `dagDualObj`, then `alg1EdgeStep G Γ k S e Y = Y`. -/
theorem alg1EdgeStep_eq_self_of_dagDualObj_le {p n : ℕ} {G : Digraph (Fin (n + 1))}
    (hG : IsRootedDag G) {Γ : Matrix (Fin p) (Fin p) ℝ} (hΓ : Γ.PosDef)
    {k : Fin n → ℝ} (hk : ∀ m, 0 < k m)
    {S : Fin n → Matrix (Fin p) (Fin p) ℝ} (hS : ∀ m, (S m).IsSymm)
    {Y : G.arcSet → Matrix (Fin p) (Fin p) ℝ} (hY : dagDualFeasible G k S Y)
    {e : G.arcSet}
    (hle : dagDualObj G Γ k S (alg1EdgeStep G Γ k S e Y) ≤ dagDualObj G Γ k S Y) :
    alg1EdgeStep G Γ k S e Y = Y := by
  rcases Fin.eq_zero_or_eq_succ e.1.2 with he₂ | ⟨j, he₂⟩
  · exact absurd (he₂ ▸ e.2) (hG.not_adj_zero e.1.1)
  · rcases Fin.eq_zero_or_eq_succ e.1.1 with he₁ | ⟨i, he₁⟩
    · rw [alg1EdgeStep_root Γ k S he₁ he₂ Y] at hle ⊢
      let B := dagEdgeResidual G k S Y e j
      have hB : B.IsSymm := isSymm_dagEdgeResidual_of_dagDualFeasible hY e (hS j)
      have hYe_feas : subproblemTwoFeasible (k j) B (Y e) :=
        (dagDualFeasible_update_root_iff hG hk hY he₁ he₂ (Y e)).mp (by simpa using hY)
      have hsub := dagDualObj_update_root_sub hG Γ k S Y he₁ he₂ (subproblemTwoSol Γ (k j) B)
      have hobj_le : subproblemTwoObj Γ (k j) B (subproblemTwoSol Γ (k j) B) ≤
          subproblemTwoObj Γ (k j) B (Y e) := by
        change dagDualObj G Γ k S (Function.update Y e (subproblemTwoSol Γ (k j) B)) ≤
          dagDualObj G Γ k S Y at hle
        linarith
      have heq : Y e = subproblemTwoSol Γ (k j) B :=
        eq_subproblemTwoSol_of_isMaxOn hΓ (hk j) hB hYe_feas hobj_le
      rw [← heq, Function.update_eq_self]
    · rw [alg1EdgeStep_interior Γ k S he₁ he₂ Y] at hle ⊢
      let A := dagEdgeResidual G k S Y e i
      let B := dagEdgeResidual G k S Y e j
      have hA : A.IsSymm := isSymm_dagEdgeResidual_of_dagDualFeasible hY e (hS i)
      have hB : B.IsSymm := isSymm_dagEdgeResidual_of_dagDualFeasible hY e (hS j)
      have hYe_feas : subproblemOneFeasible (k i) (k j) A B (Y e) :=
        (dagDualFeasible_update_interior_iff hG.isLoopless hk hY he₁ he₂ (Y e)).mp
          (by simpa using hY)
      have hsub := dagDualObj_update_interior_sub hG.isLoopless Γ k S Y he₁ he₂
        (subproblemOneSol (k i) (k j) A B)
      have hobj_le : subproblemOneObj (k i) (k j) A B (subproblemOneSol (k i) (k j) A B) ≤
          subproblemOneObj (k i) (k j) A B (Y e) := by
        change dagDualObj G Γ k S (Function.update Y e (subproblemOneSol (k i) (k j) A B)) ≤
          dagDualObj G Γ k S Y at hle
        linarith
      have heq : Y e = subproblemOneSol (k i) (k j) A B :=
        eq_subproblemOneSol_of_isMaxOn (hk i) (hk j) hA hB ⟨Y e, hYe_feas⟩ hYe_feas hobj_le
      rw [← heq, Function.update_eq_self]

/-- Canonical edge traversal order for Algorithm 1 (lines 567–575): visits all root-incident arcs
`e.1.1 = 0` first, followed by all interior arcs `e.1.1 ≠ 0`. -/
def alg1EdgeOrder {n : ℕ} (G : Digraph (Fin (n + 1))) : List G.arcSet :=
  (Finset.univ.filter fun e : G.arcSet ↦ e.1.1 = 0).toList ++
    (Finset.univ.filter fun e : G.arcSet ↦ e.1.1 ≠ 0).toList

/-- Definitional unfolding of `alg1EdgeOrder`. -/
theorem alg1EdgeOrder_def {n : ℕ} (G : Digraph (Fin (n + 1))) :
    alg1EdgeOrder G =
      (Finset.univ.filter fun e : G.arcSet ↦ e.1.1 = 0).toList ++
        (Finset.univ.filter fun e : G.arcSet ↦ e.1.1 ≠ 0).toList :=
  (rfl)

/-- Every arc `e : G.arcSet` appears in `alg1EdgeOrder G`. -/
theorem mem_alg1EdgeOrder {n : ℕ} (G : Digraph (Fin (n + 1))) (e : G.arcSet) :
    e ∈ alg1EdgeOrder G := by
  rw [alg1EdgeOrder_def, List.mem_append, Finset.mem_toList, Finset.mem_toList,
    Finset.mem_filter, Finset.mem_filter]
  by_cases h : e.1.1 = 0 <;> simp [h]

/-- One full sweep of Algorithm 1 (lines 565–576): sequentially applies `alg1EdgeStep` across all
arcs in `order`. -/
def alg1Sweep {p n : ℕ} (G : Digraph (Fin (n + 1))) (Γ : Matrix (Fin p) (Fin p) ℝ)
    (k : Fin n → ℝ) (S : Fin n → Matrix (Fin p) (Fin p) ℝ) (order : List G.arcSet)
    (Y : G.arcSet → Matrix (Fin p) (Fin p) ℝ) : G.arcSet → Matrix (Fin p) (Fin p) ℝ :=
  order.foldl (fun Y' e ↦ alg1EdgeStep G Γ k S e Y') Y

/-- Definitional unfolding of `alg1Sweep`. -/
theorem alg1Sweep_def {p n : ℕ} (G : Digraph (Fin (n + 1))) (Γ : Matrix (Fin p) (Fin p) ℝ)
    (k : Fin n → ℝ) (S : Fin n → Matrix (Fin p) (Fin p) ℝ) (order : List G.arcSet)
    (Y : G.arcSet → Matrix (Fin p) (Fin p) ℝ) :
    alg1Sweep G Γ k S order Y = order.foldl (fun Y' e ↦ alg1EdgeStep G Γ k S e Y') Y :=
  (rfl)

/-- Empty sweep of `alg1Sweep` is the identity. -/
@[simp]
theorem alg1Sweep_nil {p n : ℕ} (G : Digraph (Fin (n + 1))) (Γ : Matrix (Fin p) (Fin p) ℝ)
    (k : Fin n → ℝ) (S : Fin n → Matrix (Fin p) (Fin p) ℝ)
    (Y : G.arcSet → Matrix (Fin p) (Fin p) ℝ) :
    alg1Sweep G Γ k S [] Y = Y :=
  (rfl)

/-- Cons step of `alg1Sweep` updates along the head arc `e` and continues along `es`. -/
@[simp]
theorem alg1Sweep_cons {p n : ℕ} (G : Digraph (Fin (n + 1))) (Γ : Matrix (Fin p) (Fin p) ℝ)
    (k : Fin n → ℝ) (S : Fin n → Matrix (Fin p) (Fin p) ℝ) (e : G.arcSet)
    (es : List G.arcSet) (Y : G.arcSet → Matrix (Fin p) (Fin p) ℝ) :
    alg1Sweep G Γ k S (e :: es) Y = alg1Sweep G Γ k S es (alg1EdgeStep G Γ k S e Y) :=
  (rfl)

/-- `N` iterations of the Algorithm 1 sweep starting from `Y₀`. -/
def alg1Iterate {p n : ℕ} (G : Digraph (Fin (n + 1))) (Γ : Matrix (Fin p) (Fin p) ℝ)
    (k : Fin n → ℝ) (S : Fin n → Matrix (Fin p) (Fin p) ℝ) (order : List G.arcSet)
    (Y₀ : G.arcSet → Matrix (Fin p) (Fin p) ℝ) (N : ℕ) :
    G.arcSet → Matrix (Fin p) (Fin p) ℝ :=
  (alg1Sweep G Γ k S order)^[N] Y₀

/-- Definitional unfolding of `alg1Iterate`. -/
theorem alg1Iterate_def {p n : ℕ} (G : Digraph (Fin (n + 1))) (Γ : Matrix (Fin p) (Fin p) ℝ)
    (k : Fin n → ℝ) (S : Fin n → Matrix (Fin p) (Fin p) ℝ) (order : List G.arcSet)
    (Y₀ : G.arcSet → Matrix (Fin p) (Fin p) ℝ) (N : ℕ) :
    alg1Iterate G Γ k S order Y₀ N = (alg1Sweep G Γ k S order)^[N] Y₀ :=
  (rfl)

/-- Zeroth iterate of `alg1Iterate` equals the starting point `Y₀`. -/
@[simp]
theorem alg1Iterate_zero {p n : ℕ} (G : Digraph (Fin (n + 1))) (Γ : Matrix (Fin p) (Fin p) ℝ)
    (k : Fin n → ℝ) (S : Fin n → Matrix (Fin p) (Fin p) ℝ) (order : List G.arcSet)
    (Y₀ : G.arcSet → Matrix (Fin p) (Fin p) ℝ) :
    alg1Iterate G Γ k S order Y₀ 0 = Y₀ :=
  (rfl)

/-- Successor step of `alg1Iterate` applies one `alg1Sweep`. -/
@[simp]
theorem alg1Iterate_succ {p n : ℕ} (G : Digraph (Fin (n + 1))) (Γ : Matrix (Fin p) (Fin p) ℝ)
    (k : Fin n → ℝ) (S : Fin n → Matrix (Fin p) (Fin p) ℝ) (order : List G.arcSet)
    (Y₀ : G.arcSet → Matrix (Fin p) (Fin p) ℝ) (N : ℕ) :
    alg1Iterate G Γ k S order Y₀ (N + 1) =
      alg1Sweep G Γ k S order (alg1Iterate G Γ k S order Y₀ N) :=
  Function.iterate_succ_apply' (alg1Sweep G Γ k S order) N Y₀

/-- Primal covariance estimate returned by Algorithm 1 after `N` sweeps (lines 577–581, `(7)`).
-/
def alg1Output {p n : ℕ} (G : Digraph (Fin (n + 1))) (Γ : Matrix (Fin p) (Fin p) ℝ)
    (k : Fin n → ℝ) (S : Fin n → Matrix (Fin p) (Fin p) ℝ) (order : List G.arcSet)
    (Y₀ : G.arcSet → Matrix (Fin p) (Fin p) ℝ) (N : ℕ) :
    Fin (n + 1) → Matrix (Fin p) (Fin p) ℝ :=
  dagPrimalRecovery G Γ k S (alg1Iterate G Γ k S order Y₀ N)

/-- Definitional unfolding of `alg1Output`. -/
theorem alg1Output_def {p n : ℕ} (G : Digraph (Fin (n + 1))) (Γ : Matrix (Fin p) (Fin p) ℝ)
    (k : Fin n → ℝ) (S : Fin n → Matrix (Fin p) (Fin p) ℝ) (order : List G.arcSet)
    (Y₀ : G.arcSet → Matrix (Fin p) (Fin p) ℝ) (N : ℕ) :
    alg1Output G Γ k S order Y₀ N = dagPrimalRecovery G Γ k S (alg1Iterate G Γ k S order Y₀ N) :=
  (rfl)

/-- Root value of `alg1Output` equals `Γ`. -/
@[simp]
theorem alg1Output_zero {p n : ℕ} (G : Digraph (Fin (n + 1))) (Γ : Matrix (Fin p) (Fin p) ℝ)
    (k : Fin n → ℝ) (S : Fin n → Matrix (Fin p) (Fin p) ℝ) (order : List G.arcSet)
    (Y₀ : G.arcSet → Matrix (Fin p) (Fin p) ℝ) (N : ℕ) :
    alg1Output G Γ k S order Y₀ N 0 = Γ := by
  rw [alg1Output_def, dagPrimalRecovery_zero]

/-- Non-root vertex value of `alg1Output` at `i.succ`. -/
@[simp]
theorem alg1Output_succ {p n : ℕ} (G : Digraph (Fin (n + 1))) (Γ : Matrix (Fin p) (Fin p) ℝ)
    (k : Fin n → ℝ) (S : Fin n → Matrix (Fin p) (Fin p) ℝ) (order : List G.arcSet)
    (Y₀ : G.arcSet → Matrix (Fin p) (Fin p) ℝ) (N : ℕ) (i : Fin n) :
    alg1Output G Γ k S order Y₀ N i.succ =
      S i - (1 / k i) •
        ∑ e : G.arcSet, digraphIncidence G i.succ e • alg1Iterate G Γ k S order Y₀ N e := by
  rw [alg1Output_def, dagPrimalRecovery_succ]

/-- One sweep `alg1Sweep` along any edge list `order` preserves `dagDualFeasible`. -/
theorem dagDualFeasible_alg1Sweep {p n : ℕ} {G : Digraph (Fin (n + 1))}
    (hG : IsRootedDag G) {Γ : Matrix (Fin p) (Fin p) ℝ} (hΓ : Γ.PosDef)
    {k : Fin n → ℝ} (hk : ∀ m, 0 < k m)
    {S : Fin n → Matrix (Fin p) (Fin p) ℝ} (hS : ∀ m, (S m).IsSymm)
    {Y : G.arcSet → Matrix (Fin p) (Fin p) ℝ} (hY : dagDualFeasible G k S Y)
    (order : List G.arcSet) :
    dagDualFeasible G k S (alg1Sweep G Γ k S order Y) := by
  induction order generalizing Y with
  | nil => exact hY
  | cons e es ih =>
    rw [alg1Sweep_cons]
    exact ih (dagDualFeasible_alg1EdgeStep hG hΓ hk hS hY e)

/-- One sweep `alg1Sweep` along any edge list `order` non-strictly increases `dagDualObj`. -/
theorem dagDualObj_le_alg1Sweep {p n : ℕ} {G : Digraph (Fin (n + 1))}
    (hG : IsRootedDag G) {Γ : Matrix (Fin p) (Fin p) ℝ} (hΓ : Γ.PosDef)
    {k : Fin n → ℝ} (hk : ∀ m, 0 < k m)
    {S : Fin n → Matrix (Fin p) (Fin p) ℝ} (hS : ∀ m, (S m).IsSymm)
    {Y : G.arcSet → Matrix (Fin p) (Fin p) ℝ} (hY : dagDualFeasible G k S Y)
    (order : List G.arcSet) :
    dagDualObj G Γ k S Y ≤ dagDualObj G Γ k S (alg1Sweep G Γ k S order Y) := by
  induction order generalizing Y with
  | nil => rw [alg1Sweep_nil]
  | cons e es ih =>
    rw [alg1Sweep_cons]
    exact (dagDualObj_le_alg1EdgeStep hG hΓ hk hS hY e).trans
      (ih (dagDualFeasible_alg1EdgeStep hG hΓ hk hS hY e))

/-- Every iterate `alg1Iterate G Γ k S order Y₀ N` preserves dual feasibility
`dagDualFeasible`. -/
theorem dagDualFeasible_alg1Iterate {p n : ℕ} {G : Digraph (Fin (n + 1))}
    (hG : IsRootedDag G) {Γ : Matrix (Fin p) (Fin p) ℝ} (hΓ : Γ.PosDef)
    {k : Fin n → ℝ} (hk : ∀ m, 0 < k m)
    {S : Fin n → Matrix (Fin p) (Fin p) ℝ} (hS : ∀ m, (S m).IsSymm)
    {Y₀ : G.arcSet → Matrix (Fin p) (Fin p) ℝ} (hY₀ : dagDualFeasible G k S Y₀)
    (order : List G.arcSet) (N : ℕ) :
    dagDualFeasible G k S (alg1Iterate G Γ k S order Y₀ N) := by
  induction N with
  | zero => exact hY₀
  | succ N ih =>
    rw [alg1Iterate_succ]
    exact dagDualFeasible_alg1Sweep hG hΓ hk hS ih order

/-- Monotonicity of the dual objective along the iterates of Algorithm 1:
`N ↦ dagDualObj G Γ k S (alg1Iterate G Γ k S order Y₀ N)` is monotone on `ℕ`. -/
theorem monotone_dagDualObj_alg1Iterate {p n : ℕ} {G : Digraph (Fin (n + 1))}
    (hG : IsRootedDag G) {Γ : Matrix (Fin p) (Fin p) ℝ} (hΓ : Γ.PosDef)
    {k : Fin n → ℝ} (hk : ∀ m, 0 < k m)
    {S : Fin n → Matrix (Fin p) (Fin p) ℝ} (hS : ∀ m, (S m).IsSymm)
    {Y₀ : G.arcSet → Matrix (Fin p) (Fin p) ℝ} (hY₀ : dagDualFeasible G k S Y₀)
    (order : List G.arcSet) :
    Monotone (fun N ↦ dagDualObj G Γ k S (alg1Iterate G Γ k S order Y₀ N)) :=
  monotone_nat_of_le_succ fun N ↦ by
    rw [alg1Iterate_succ]
    exact dagDualObj_le_alg1Sweep hG hΓ hk hS
      (dagDualFeasible_alg1Iterate hG hΓ hk hS hY₀ order N) order

/-- At every iteration `N`, the recovered covariance matrix `alg1Output G Γ k S order Y₀ N v` is
strictly positive definite at every vertex `v`. -/
theorem posDef_alg1Output {p n : ℕ} {G : Digraph (Fin (n + 1))}
    (hG : IsRootedDag G) {Γ : Matrix (Fin p) (Fin p) ℝ} (hΓ : Γ.PosDef)
    {k : Fin n → ℝ} (hk : ∀ m, 0 < k m)
    {S : Fin n → Matrix (Fin p) (Fin p) ℝ} (hS : ∀ m, (S m).IsSymm)
    {Y₀ : G.arcSet → Matrix (Fin p) (Fin p) ℝ} (hY₀ : dagDualFeasible G k S Y₀)
    (order : List G.arcSet) (N : ℕ) :
    ∀ v : Fin (n + 1), (alg1Output G Γ k S order Y₀ N v).PosDef := by
  rw [alg1Output_def]
  exact posDef_dagPrimalRecovery hΓ hk (dagDualFeasible_alg1Iterate hG hΓ hk hS hY₀ order N)

/-- **Fixed-point KKT certification**: if `Y` is dual-feasible and fixed by every single-edge
update `alg1EdgeStep G Γ k S e Y = Y`, then `Q̂ = dagPrimalRecovery G Γ k S Y` is primal-feasible
for `(4)` and satisfies complementary slackness
`(Y e * ((Q̂ e.1.1)⁻¹ - (Q̂ e.1.2)⁻¹)).trace = 0` on every arc `e : G.arcSet`. -/
theorem kkt_of_alg1EdgeStep_eq {p n : ℕ} {G : Digraph (Fin (n + 1))}
    (hG : IsRootedDag G) {Γ : Matrix (Fin p) (Fin p) ℝ} (hΓ : Γ.PosDef)
    {k : Fin n → ℝ} (hk : ∀ i, 0 < k i)
    {S : Fin n → Matrix (Fin p) (Fin p) ℝ} (hS : ∀ i, (S i).IsSymm)
    {Y : G.arcSet → Matrix (Fin p) (Fin p) ℝ} (hY : dagDualFeasible G k S Y)
    (hfix : ∀ e : G.arcSet, alg1EdgeStep G Γ k S e Y = Y) :
    dagPrimalFeasible G Γ (dagPrimalRecovery G Γ k S Y) ∧
      ∀ e : G.arcSet,
        (Y e * ((dagPrimalRecovery G Γ k S Y e.1.1)⁻¹ -
          (dagPrimalRecovery G Γ k S Y e.1.2)⁻¹)).trace = 0 := by
  let QHat := dagPrimalRecovery G Γ k S Y
  have harc : ∀ e : G.arcSet,
      QHat e.1.1 ≤ QHat e.1.2 ∧ (Y e * ((QHat e.1.1)⁻¹ - (QHat e.1.2)⁻¹)).trace = 0 := by
    intro e
    have he_val : alg1EdgeStep G Γ k S e Y e = Y e := congrFun (hfix e) e
    rcases Fin.eq_zero_or_eq_succ e.1.2 with he₂ | ⟨j, he₂⟩
    · exact absurd (he₂ ▸ e.2) (hG.not_adj_zero e.1.1)
    · rcases Fin.eq_zero_or_eq_succ e.1.1 with he₁ | ⟨i, he₁⟩
      · rw [alg1EdgeStep_root Γ k S he₁ he₂ Y, Function.update_self] at he_val
        let B := dagEdgeResidual G k S Y e j
        have hB : B.IsSymm := isSymm_dagEdgeResidual_of_dagDualFeasible hY e (hS j)
        have hinc_j : digraphIncidence G j.succ e = -1 :=
          he₂ ▸ digraphIncidence_snd_of_isLoopless hG.isLoopless e
        have hQj_eq : QHat j.succ = B + (1 / k j) • subproblemTwoSol Γ (k j) B := by
          dsimp only [QHat, B]
          rw [dagPrimalRecovery_succ, sub_inv_smul_sum_self_eq G k S Y e j, hinc_j,
            neg_one_smul, smul_neg, sub_neg_eq_add, he_val]
        obtain ⟨_, hΓ_le, _, htr⟩ := subproblemTwoSol_kkt hΓ (hk j) hB
        rw [he₁, he₂, show QHat 0 = Γ from dagPrimalRecovery_zero G Γ k S Y, hQj_eq, ← he_val]
        exact ⟨hΓ_le, htr⟩
      · rw [alg1EdgeStep_interior Γ k S he₁ he₂ Y, Function.update_self] at he_val
        let A := dagEdgeResidual G k S Y e i
        let B := dagEdgeResidual G k S Y e j
        have hA : A.IsSymm := isSymm_dagEdgeResidual_of_dagDualFeasible hY e (hS i)
        have hB : B.IsSymm := isSymm_dagEdgeResidual_of_dagDualFeasible hY e (hS j)
        have hfeas : ∃ Y₀, subproblemOneFeasible (k i) (k j) A B Y₀ :=
          ⟨Y e, (dagDualFeasible_update_interior_iff hG.isLoopless hk hY he₁ he₂ (Y e)).mp
            (by simpa using hY)⟩
        have hinc_i : digraphIncidence G i.succ e = 1 :=
          he₁ ▸ digraphIncidence_fst_of_isLoopless hG.isLoopless e
        have hinc_j : digraphIncidence G j.succ e = -1 :=
          he₂ ▸ digraphIncidence_snd_of_isLoopless hG.isLoopless e
        have hQi_eq : QHat i.succ = A - (1 / k i) • subproblemOneSol (k i) (k j) A B := by
          dsimp only [QHat, A]
          rw [dagPrimalRecovery_succ, sub_inv_smul_sum_self_eq G k S Y e i, hinc_i, one_smul,
            he_val]
        have hQj_eq : QHat j.succ = B + (1 / k j) • subproblemOneSol (k i) (k j) A B := by
          dsimp only [QHat, B]
          rw [dagPrimalRecovery_succ, sub_inv_smul_sum_self_eq G k S Y e j, hinc_j,
            neg_one_smul, smul_neg, sub_neg_eq_add, he_val]
        obtain ⟨_, _, hQi_le, _, htr⟩ := subproblemOneSol_kkt (hk i) (hk j) hA hB hfeas
        rw [he₁, he₂, hQi_eq, hQj_eq, ← he_val]
        exact ⟨hQi_le, htr⟩
  refine ⟨dagPrimalFeasible_iff.mpr ⟨dagPrimalRecovery_zero G Γ k S Y, ?_, fun u v huv ↦ ?_⟩,
    fun e ↦ (harc e).2⟩
  · exact fun v ↦ (posDef_dagPrimalRecovery hΓ hk hY v).posSemidef
  · exact (harc ⟨(u, v), huv⟩).1

/-- If a full sweep `alg1Sweep G Γ k S order Y` achieves no strict increase in `dagDualObj`, then
every arc update along `order` already fixes `Y`. -/
theorem forall_alg1EdgeStep_eq_of_alg1Sweep_obj_le {p n : ℕ} {G : Digraph (Fin (n + 1))}
    (hG : IsRootedDag G) {Γ : Matrix (Fin p) (Fin p) ℝ} (hΓ : Γ.PosDef)
    {k : Fin n → ℝ} (hk : ∀ i, 0 < k i)
    {S : Fin n → Matrix (Fin p) (Fin p) ℝ} (hS : ∀ i, (S i).IsSymm)
    {Y : G.arcSet → Matrix (Fin p) (Fin p) ℝ} (hY : dagDualFeasible G k S Y)
    (order : List G.arcSet)
    (hle : dagDualObj G Γ k S (alg1Sweep G Γ k S order Y) ≤ dagDualObj G Γ k S Y) :
    ∀ e ∈ order, alg1EdgeStep G Γ k S e Y = Y := by
  induction order generalizing Y with
  | nil => intro e he; cases he
  | cons e₀ es ih =>
    rw [alg1Sweep_cons] at hle
    have hY₁ : dagDualFeasible G k S (alg1EdgeStep G Γ k S e₀ Y) :=
      dagDualFeasible_alg1EdgeStep hG hΓ hk hS hY e₀
    have h01 : dagDualObj G Γ k S Y ≤ dagDualObj G Γ k S (alg1EdgeStep G Γ k S e₀ Y) :=
      dagDualObj_le_alg1EdgeStep hG hΓ hk hS hY e₀
    have h12 : dagDualObj G Γ k S (alg1EdgeStep G Γ k S e₀ Y) ≤
        dagDualObj G Γ k S (alg1Sweep G Γ k S es (alg1EdgeStep G Γ k S e₀ Y)) :=
      dagDualObj_le_alg1Sweep hG hΓ hk hS hY₁ es
    have he₀ : alg1EdgeStep G Γ k S e₀ Y = Y :=
      alg1EdgeStep_eq_self_of_dagDualObj_le hG hΓ hk hS hY (h12.trans hle)
    have hes : ∀ e ∈ es, alg1EdgeStep G Γ k S e Y = Y := by
      have hle' : dagDualObj G Γ k S (alg1Sweep G Γ k S es (alg1EdgeStep G Γ k S e₀ Y)) ≤
          dagDualObj G Γ k S (alg1EdgeStep G Γ k S e₀ Y) :=
        hle.trans h01
      simpa only [he₀] using ih hY₁ hle'
    intro e he
    rcases List.mem_cons.mp he with rfl | hes_mem
    · exact he₀
    · exact hes e hes_mem

/-- **Global Primal/Dual Optimality at Sweep Stationarity**: whenever a full Algorithm 1 sweep
`alg1Sweep G Γ k S (alg1EdgeOrder G) Y` achieves no strict dual objective increase, `Y` is a
global maximizer of `dagDualObj` (, `(6)`), `Q̂ = dagPrimalRecovery G Γ k S Y`
(`(7)`) is primal-feasible and the unique global minimizer of `dagPrimalObj`
(, `(4)`), and strong duality holds
(`dagDualObj G Γ k S Y = dagPrimalObj k S Q̂`). -/
theorem isMinOn_dagPrimalRecovery_of_alg1Sweep_obj_le {p n : ℕ}
    {G : Digraph (Fin (n + 1))} (hG : IsRootedDag G)
    {Γ : Matrix (Fin p) (Fin p) ℝ} (hΓ : Γ.PosDef)
    {k : Fin n → ℝ} (hk : ∀ i, 0 < k i)
    {S : Fin n → Matrix (Fin p) (Fin p) ℝ} (hS : ∀ i, (S i).IsSymm)
    {Y : G.arcSet → Matrix (Fin p) (Fin p) ℝ} (hY : dagDualFeasible G k S Y)
    (hle : dagDualObj G Γ k S (alg1Sweep G Γ k S (alg1EdgeOrder G) Y) ≤
      dagDualObj G Γ k S Y) :
    let QHat := dagPrimalRecovery G Γ k S Y
    dagDualObj G Γ k S Y = dagPrimalObj k S QHat ∧
      IsMaxOn (dagDualObj G Γ k S) {Y' | dagDualFeasible G k S Y'} Y ∧
      dagPrimalFeasible G Γ QHat ∧
      IsMinOn (dagPrimalObj k S) {Q | dagPrimalFeasible G Γ Q} QHat ∧
      ∀ Q, dagPrimalFeasible G Γ Q →
        IsMinOn (dagPrimalObj k S) {Q' | dagPrimalFeasible G Γ Q'} Q → Q = QHat := by
  have hfix : ∀ e : G.arcSet, alg1EdgeStep G Γ k S e Y = Y := fun e ↦
    forall_alg1EdgeStep_eq_of_alg1Sweep_obj_le hG hΓ hk hS hY (alg1EdgeOrder G) hle e
      (mem_alg1EdgeOrder G e)
  obtain ⟨hQHat_feas, hcomp⟩ := kkt_of_alg1EdgeStep_eq hG hΓ hk hS hY hfix
  obtain ⟨hstrong, hmax, hmin⟩ :=
    dagPrimalRecovery_isMinOn_of_complementarySlackness hG hΓ hk hY hQHat_feas hcomp
  refine ⟨hstrong, hmax, hQHat_feas, hmin, fun Q hQ_feas hQ_min ↦ ?_⟩
  exact eq_of_isMinOn_dagPrimalObj hG hΓ hk hQ_feas hQHat_feas hQ_min hmin

/-- **Fixed-point global optimality of Algorithm 1**: if `Y` is a fixed point of a full
`alg1EdgeOrder G` sweep (`alg1Sweep G Γ k S (alg1EdgeOrder G) Y = Y`), then `Y` maximizes `(6)`
and `Q̂ = dagPrimalRecovery G Γ k S Y` is the unique global minimizer of `(4)`. -/
theorem isMinOn_dagPrimalRecovery_of_alg1Sweep_eq {p n : ℕ}
    {G : Digraph (Fin (n + 1))} (hG : IsRootedDag G)
    {Γ : Matrix (Fin p) (Fin p) ℝ} (hΓ : Γ.PosDef)
    {k : Fin n → ℝ} (hk : ∀ i, 0 < k i)
    {S : Fin n → Matrix (Fin p) (Fin p) ℝ} (hS : ∀ i, (S i).IsSymm)
    {Y : G.arcSet → Matrix (Fin p) (Fin p) ℝ} (hY : dagDualFeasible G k S Y)
    (heq : alg1Sweep G Γ k S (alg1EdgeOrder G) Y = Y) :
    let QHat := dagPrimalRecovery G Γ k S Y
    dagDualObj G Γ k S Y = dagPrimalObj k S QHat ∧
      IsMaxOn (dagDualObj G Γ k S) {Y' | dagDualFeasible G k S Y'} Y ∧
      dagPrimalFeasible G Γ QHat ∧
      IsMinOn (dagPrimalObj k S) {Q | dagPrimalFeasible G Γ Q} QHat ∧
      ∀ Q, dagPrimalFeasible G Γ Q →
        IsMinOn (dagPrimalObj k S) {Q' | dagPrimalFeasible G Γ Q'} Q → Q = QHat :=
  have hle : dagDualObj G Γ k S (alg1Sweep G Γ k S (alg1EdgeOrder G) Y) ≤
      dagDualObj G Γ k S Y := by rw [heq]
  isMinOn_dagPrimalRecovery_of_alg1Sweep_obj_le hG hΓ hk hS hY hle

end Algorithm1

end

end Papers.arxiv_2306_04084
