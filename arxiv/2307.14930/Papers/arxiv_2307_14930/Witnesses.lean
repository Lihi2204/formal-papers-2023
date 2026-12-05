module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Arroyuelo, Adrián Gómez-Brandón,
   Gonzalo Navarro, "Evaluating Regular Path Queries on Compressed Adjacency Matrices",
   arXiv:2307.14930, https://arxiv.org/abs/2307.14930. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_14930.BaselineCSR
public import Papers.arxiv_2307_14930.K2TreeOps
public import Papers.arxiv_2307_14930.RegularPathQueries
public import Papers.arxiv_2307_14930.RestrictedClosures

import Cslib.Computability.Languages.Language

/-!
# Concrete Non-Degenerate Intended-Domain Witnesses

Provides unconditional, non-degenerate finite-graph witnesses exercising all main structures,
predicates, and theorems of the formalization on a 4-vertex, 4-label transit graph inspired by
the NYC subway/walk 2RPQ example in Section 1 (`main.tex:76-78`).

## Main definitions

* `nycGraph`: 4-vertex (`Fin (2 ^ 2)`), 4-label (`walk`, `N`, `Q`, `R`) directed labeled graph
  with a nontrivial `N`/`Q` 2-cycle and an `R` edge traversed in reverse.
* `nycExpr`, `nycQuery`, `nycBoundQuery`, `nycCellQuery`, `nycInverseExpr`: concrete 2REs and
  2RPQs exercising Kleene plus, alternation, concatenation, inverse labels, and endpoint
  restrictions.
* `nycWalkTree`, `nycNTree`, `nycWalkDual`, `nycNDual`: canonical `k²`-tree and well-formed
  dual CSR/CSC encodings of `nycGraph` adjacency matrices.

## Main results

* `nycQuery_joint_witness`: jointly witnesses `TwoWayRPQ.HasDistinctVars`, nontrivial true and
  false pairs in `matrixEval2RPQ`, existence of a valid partial assignment in `eval2RPQ`, and
  exact agreement with `evalOptimized2RPQ`.
* `nycBound_and_inverse_witness`: witnesses bound-endpoint restriction pushdown and two-step
  inverse traversal (`^R / ^walk`).
* `furman_scc_and_restricted_closure_witness`: jointly witnesses Furman's iterative squaring,
  nontrivial multi-vertex SCC condensation, column-restricted closure iteration, and fused
  closure-product iteration.
* `k2tree_and_csr_joint_witness`: jointly witnesses `K2Tree.IsCanonical`,
  `DualSparseMatrix.IsWellFormed`, `queueSum`, cross-engine sum and Schoor multiplication
  agreement, lazy transposed multiplication, and restricted multiplication/lookup.
-/

public section

namespace Papers.arxiv_2307_14930

open scoped Matrix

/-! ### Concrete NYC-style 4-vertex transit graph (`main.tex:76-78`) -/

/-- A 4-vertex (`Fin (2 ^ 2)`), 4-label directed labeled graph modeling the NYC transit example
(`0 = walk`, `1 = N`, `2 = Q`, `3 = R`, `main.tex:76-78`):
`0 --walk--> 1`, `2 --walk--> 3`, `1 --N--> 2`, `2 --Q--> 1`, `3 --R--> 0`. -/
public def nycGraph : LabeledGraph (Fin (2 ^ 2)) (Fin 4) :=
  ⟨{(0, 0, 1), (2, 0, 3), (1, 1, 2), (2, 2, 1), (3, 3, 0)}⟩

/-- Two-way regular expression `walk / (N | Q | ^R)^+ / walk` (`main.tex:76-78`). -/
public def nycExpr : TwoWayRegex (Fin 4) :=
  .concat (.atom (.fwd 0))
    (.concat (.plus (.alt (.atom (.fwd 1)) (.alt (.atom (.fwd 2)) (.atom (.inv 3)))))
      (.atom (.fwd 0)))

/-- Two-way regular expression `^R / ^walk` exercising chained inverse labels. -/
public def nycInverseExpr : TwoWayRegex (Fin 4) :=
  .concat (.atom (.inv 3)) (.atom (.inv 0))

/-- Open-endpoint 2RPQ `(?x, nycExpr, ?y)` with distinct variables `0 ≠ 1`. -/
public def nycQuery : TwoWayRPQ (Fin 2) (Fin (2 ^ 2)) (Fin 4) :=
  ⟨.var 0, nycExpr, .var 1⟩

/-- Source-bound 2RPQ `(0, nycExpr, ?y)` exercising row-restriction pushdown. -/
public def nycBoundQuery : TwoWayRPQ (Fin 2) (Fin (2 ^ 2)) (Fin 4) :=
  ⟨.const 0, nycExpr, .var 1⟩

/-- Endpoint-bound 2RPQ `(0, nycExpr, 3)` exercising cell-restriction pushdown. -/
public def nycCellQuery : TwoWayRPQ (Fin 2) (Fin (2 ^ 2)) (Fin 4) :=
  ⟨.const 0, nycExpr, .const 3⟩

/-- Adjacency matrix of `walk` (`label 0`) in `nycGraph`. -/
public def nycWalkMat : BoolMatrix (Fin (2 ^ 2)) :=
  labelMatrix nycGraph 0

/-- Adjacency matrix of `N` (`label 1`) in `nycGraph`. -/
public def nycNMat : BoolMatrix (Fin (2 ^ 2)) :=
  labelMatrix nycGraph 1

/-- Combined transit matrix `walk + N + Q` with edges `0 → 1`, `1 → 2`, `2 → 1`, `2 → 3`. -/
public def nycDagMatrix : BoolMatrix (Fin (2 ^ 2)) :=
  bAdd nycWalkMat (bAdd nycNMat (labelMatrix nycGraph 2))

/-- Canonical height-2 `k²`-tree encoding `nycWalkMat`. -/
public def nycWalkTree : K2Tree 2 :=
  K2Tree.ofMatrix nycWalkMat

/-- Canonical height-2 `k²`-tree encoding `nycNMat`. -/
public def nycNTree : K2Tree 2 :=
  K2Tree.ofMatrix nycNMat

/-- Well-formed dual CSR/CSC baseline encoding `nycWalkMat`. -/
public def nycWalkDual : DualSparseMatrix (Fin (2 ^ 2)) :=
  DualSparseMatrix.ofMatrix nycWalkMat

/-- Well-formed dual CSR/CSC baseline encoding `nycNMat`. -/
public def nycNDual : DualSparseMatrix (Fin (2 ^ 2)) :=
  DualSparseMatrix.ofMatrix nycNMat

/-! ### Private helper facts on `nycGraph` -/

private theorem nycGraph_edge_iff (u v : Fin (2 ^ 2)) (p : Fin 4) :
    (u, p, v) ∈ nycGraph.edges ↔
      (u = 0 ∧ p = 0 ∧ v = 1) ∨ (u = 2 ∧ p = 0 ∧ v = 3) ∨
      (u = 1 ∧ p = 1 ∧ v = 2) ∨ (u = 2 ∧ p = 2 ∧ v = 1) ∨
      (u = 3 ∧ p = 3 ∧ v = 0) := by
  simp [nycGraph]

private theorem nycExpr_eval_0_3 : eval2RE nycGraph nycExpr 0 3 = true := by
  rw [eval2RE_eq_true_iff_exists_path]
  refine ⟨[.fwd 0, .fwd 1, .fwd 0], ?_, ?_⟩
  · change [.fwd 0] ++ ([.fwd 1] ++ [.fwd 0]) ∈ nycExpr.lang
    rw [nycExpr, TwoWayRegex.lang_concat]
    refine Language.mem_mul.mpr ⟨[.fwd 0], ?_, [.fwd 1] ++ [.fwd 0], ?_, rfl⟩
    · rw [TwoWayRegex.lang_atom]; rfl
    · rw [TwoWayRegex.lang_concat]
      refine Language.mem_mul.mpr ⟨[.fwd 1], ?_, [.fwd 0], ?_, rfl⟩
      · rw [TwoWayRegex.lang_plus]
        refine Language.mem_mul.mpr ⟨[], ?_, [.fwd 1], ?_, rfl⟩
        · exact Language.mem_kstar.mpr ⟨[], rfl, fun _ h ↦ by simp at h⟩
        · rw [TwoWayRegex.lang_alt]
          left
          rw [TwoWayRegex.lang_atom]; rfl
      · rw [TwoWayRegex.lang_atom]; rfl
  · refine HasLabeledPath.cons (y := 1) ?_
      (HasLabeledPath.cons (y := 2) ?_ (HasLabeledPath.cons (y := 3) ?_ (.nil 3)))
    · rw [completionEdge_fwd_iff]; simp [nycGraph]
    · rw [completionEdge_fwd_iff]; simp [nycGraph]
    · rw [completionEdge_fwd_iff]; simp [nycGraph]

private theorem nycMid_closed {a b : Fin (2 ^ 2)} {w : List (TwoWayLabel (Fin 4))}
    (hw : w ∈ KStar.kstar (TwoWayRegex.alt (.atom (.fwd 1))
      (.alt (.atom (.fwd 2)) (.atom (.inv 3)))).lang)
    (hp : HasLabeledPath nycGraph a b w)
    (ha : a = 1 ∨ a = 2) : b = 1 ∨ b = 2 := by
  rw [Language.mem_kstar] at hw
  rcases hw with ⟨L, rfl, hL⟩
  induction L generalizing a with
  | nil =>
    simp only [List.flatten_nil] at hp
    rw [hasLabeledPath_nil_iff] at hp
    exact hp ▸ ha
  | cons u us ih =>
    simp only [List.flatten_cons] at hp
    rw [hasLabeledPath_append_iff] at hp
    rcases hp with ⟨m, hpm, hpb⟩
    have hu := hL u List.mem_cons_self
    rw [TwoWayRegex.lang_alt, TwoWayRegex.lang_alt, TwoWayRegex.lang_atom,
      TwoWayRegex.lang_atom, TwoWayRegex.lang_atom, Language.mem_add, Language.mem_add] at hu
    have hm : m = 1 ∨ m = 2 := by
      rcases hu with hu1 | hu2 | hu3
      · rw [Language.mem_singleton] at hu1
        subst hu1
        rw [hasLabeledPath_singleton_iff, completionEdge_fwd_iff, nycGraph_edge_iff] at hpm
        rcases hpm with ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, _, rfl⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩
        · exact absurd h (by decide)
        · exact absurd h (by decide)
        · exact Or.inr rfl
        · exact absurd h (by decide)
        · exact absurd h (by decide)
      · rw [Language.mem_singleton] at hu2
        subst hu2
        rw [hasLabeledPath_singleton_iff, completionEdge_fwd_iff, nycGraph_edge_iff] at hpm
        rcases hpm with ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, _, rfl⟩ | ⟨_, h, _⟩
        · exact absurd h (by decide)
        · exact absurd h (by decide)
        · exact absurd h (by decide)
        · exact Or.inl rfl
        · exact absurd h (by decide)
      · rw [Language.mem_singleton] at hu3
        subst hu3
        rw [hasLabeledPath_singleton_iff, completionEdge_inv_iff, nycGraph_edge_iff] at hpm
        rcases hpm with ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, _, ha0⟩
        · exact absurd h (by decide)
        · exact absurd h (by decide)
        · exact absurd h (by decide)
        · exact absurd h (by decide)
        · rcases ha with rfl | rfl <;> exact absurd ha0 (by decide)
    exact ih hm (fun v hv ↦ hL v (List.mem_cons_of_mem _ hv)) hpb

private theorem nycExpr_eval_0_1 : eval2RE nycGraph nycExpr 0 1 = false := by
  cases h : eval2RE nycGraph nycExpr 0 1 with
  | false => rfl
  | true =>
    exfalso
    rw [eval2RE_eq_true_iff_exists_path] at h
    rcases h with ⟨w, hw, hp⟩
    rw [nycExpr, TwoWayRegex.lang_concat] at hw
    rcases Language.mem_mul.mp hw with ⟨w1, hw1, w23, hw23, rfl⟩
    rw [TwoWayRegex.lang_atom, Language.mem_singleton] at hw1
    subst hw1
    rw [hasLabeledPath_append_iff] at hp
    rcases hp with ⟨m1, hp1, hp23⟩
    rw [hasLabeledPath_singleton_iff, completionEdge_fwd_iff] at hp1
    have hm1 : m1 = 1 := by
      rw [nycGraph_edge_iff] at hp1
      rcases hp1 with ⟨_, _, rfl⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩
      · rfl
      · exact absurd h (by decide)
      · exact absurd h (by decide)
      · exact absurd h (by decide)
      · exact absurd h (by decide)
    subst hm1
    rw [TwoWayRegex.lang_concat] at hw23
    rcases Language.mem_mul.mp hw23 with ⟨w2, hw2, w3, hw3, rfl⟩
    rw [TwoWayRegex.lang_atom, Language.mem_singleton] at hw3
    subst hw3
    rw [hasLabeledPath_append_iff] at hp23
    rcases hp23 with ⟨m2, hp2, hp3⟩
    rw [hasLabeledPath_singleton_iff, completionEdge_fwd_iff] at hp3
    have hm2 : m2 = 0 := by
      rw [nycGraph_edge_iff] at hp3
      rcases hp3 with ⟨rfl, _, _⟩ | ⟨_, _, h⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩
      · rfl
      · exact absurd h (by decide)
      · exact absurd h (by decide)
      · exact absurd h (by decide)
      · exact absurd h (by decide)
    subst hm2
    rw [TwoWayRegex.lang_plus] at hw2
    rcases Language.mem_mul.mp hw2 with ⟨u, hu, v, hv, rfl⟩
    rw [Language.mem_kstar] at hu
    rcases hu with ⟨L, rfl, hL⟩
    have hstar : (L ++ [v]).flatten ∈ KStar.kstar (TwoWayRegex.alt (.atom (.fwd 1))
        (.alt (.atom (.fwd 2)) (.atom (.inv 3)))).lang := by
      refine Language.mem_kstar.mpr ⟨L ++ [v], rfl, fun s hs ↦ ?_⟩
      rw [List.mem_append, List.mem_singleton] at hs
      rcases hs with hsL | rfl
      · exact hL s hsL
      · exact hv
    have hp2' : HasLabeledPath nycGraph 1 0 (L ++ [v]).flatten := by
      simpa [List.flatten_append] using hp2
    rcases nycMid_closed hstar hp2' (Or.inl rfl) with h0 | h0 <;> exact absurd h0 (by decide)

/-! ### Joint non-degenerate witnesses -/

/-- Joint non-degenerate witness for `TwoWayRPQ`, `eval2RPQ`, `matrixEval2RPQ`, and
`evalOptimized2RPQ` on the 4-vertex NYC transit graph (`main.tex:76-78, 163-169, 281-315`). -/
public theorem nycQuery_joint_witness :
    nycQuery.HasDistinctVars ∧
    matrixEval2RPQ nycGraph nycQuery 0 3 = true ∧
    matrixEval2RPQ nycGraph nycQuery 0 1 = false ∧
    evalOptimized2RPQ nycGraph nycQuery = matrixEval2RPQ nycGraph nycQuery ∧
    ∃ μ ∈ eval2RPQ nycGraph nycQuery, μ 0 = some 0 ∧ μ 1 = some 3 := by
  have hdist : nycQuery.HasDistinctVars := by
    rw [TwoWayRPQ.hasDistinctVars_iff]
    intro u v hu hv
    cases hu
    cases hv
    decide
  have htrue : matrixEval2RPQ nycGraph nycQuery 0 3 = true := by
    rw [nycQuery, matrixEval2RPQ_var_var]; exact nycExpr_eval_0_3
  have hfalse : matrixEval2RPQ nycGraph nycQuery 0 1 = false := by
    rw [nycQuery, matrixEval2RPQ_var_var]; exact nycExpr_eval_0_1
  have hopt : evalOptimized2RPQ nycGraph nycQuery = matrixEval2RPQ nycGraph nycQuery :=
    evalOptimized2RPQ_eq_matrixEval2RPQ nycGraph nycQuery
  have hassign : ∃ μ ∈ eval2RPQ nycGraph nycQuery, μ 0 = some 0 ∧ μ 1 = some 3 := by
    have h := (matrixEval2RPQ_eq_true_iff_exists_assign nycGraph nycQuery hdist 0 3).mp htrue
    rcases h with ⟨μ, hμ, h0, h1⟩
    exact ⟨μ, hμ, by simpa [nycQuery] using h0, by simpa [nycQuery] using h1⟩
  exact ⟨hdist, htrue, hfalse, hopt, hassign⟩

/-- Joint witness for bound-endpoint 2RPQ restriction pushdown (`nycBoundQuery`, `nycCellQuery`)
and chained inverse-label evaluation (`nycInverseExpr = ^R / ^walk`). -/
public theorem nycBound_and_inverse_witness :
    evalOptimized2RPQ nycGraph nycBoundQuery 0 3 = true ∧
    evalOptimized2RPQ nycGraph nycBoundQuery 2 3 = false ∧
    evalOptimized2RPQ nycGraph nycCellQuery 0 3 = true ∧
    evalOptimized2RPQ nycGraph nycCellQuery 0 1 = false ∧
    eval2RE nycGraph nycInverseExpr 0 2 = true := by
  have hb03 : evalOptimized2RPQ nycGraph nycBoundQuery 0 3 = true := by
    rw [evalOptimized2RPQ_eq_matrixEval2RPQ, nycBoundQuery, matrixEval2RPQ_const_var,
      rowRestrict_eq_true_iff]
    exact ⟨rfl, nycExpr_eval_0_3⟩
  have hb23 : evalOptimized2RPQ nycGraph nycBoundQuery 2 3 = false := by
    rw [evalOptimized2RPQ_eq_matrixEval2RPQ, nycBoundQuery, matrixEval2RPQ_const_var]
    cases h : rowRestrict 0 (eval2RE nycGraph nycExpr) 2 3 with
    | false => rfl
    | true =>
      rw [rowRestrict_eq_true_iff] at h
      exact absurd h.1 (by decide)
  have hc03 : evalOptimized2RPQ nycGraph nycCellQuery 0 3 = true := by
    rw [evalOptimized2RPQ_eq_matrixEval2RPQ, nycCellQuery, matrixEval2RPQ_const_const,
      cellRestrict_eq_true_iff]
    exact ⟨rfl, nycExpr_eval_0_3, rfl⟩
  have hc01 : evalOptimized2RPQ nycGraph nycCellQuery 0 1 = false := by
    rw [evalOptimized2RPQ_eq_matrixEval2RPQ, nycCellQuery, matrixEval2RPQ_const_const]
    cases h : cellRestrict 0 3 (eval2RE nycGraph nycExpr) 0 1 with
    | false => rfl
    | true =>
      rw [cellRestrict_eq_true_iff] at h
      exact absurd h.2.2 (by decide)
  have hinv : eval2RE nycGraph nycInverseExpr 0 2 = true := by
    rw [eval2RE_eq_true_iff_exists_path]
    refine ⟨[.inv 3, .inv 0], ?_, ?_⟩
    · change [.inv 3] ++ [.inv 0] ∈ nycInverseExpr.lang
      rw [nycInverseExpr, TwoWayRegex.lang_concat]
      exact Language.mem_mul.mpr ⟨[.inv 3], by rw [TwoWayRegex.lang_atom]; rfl,
        [.inv 0], by rw [TwoWayRegex.lang_atom]; rfl, rfl⟩
    · refine HasLabeledPath.cons (y := 3) ?_ (HasLabeledPath.cons (y := 2) ?_ (.nil 2))
      · rw [completionEdge_inv_iff]; simp [nycGraph]
      · rw [completionEdge_inv_iff]; simp [nycGraph]
  exact ⟨hb03, hb23, hc03, hc01, hinv⟩

private theorem nycDag_edge_01 : nycDagMatrix 0 1 = true := by
  rw [nycDagMatrix, bAdd_eq_true_iff]
  left
  rw [nycWalkMat, labelMatrix_eq_true_iff]
  simp [nycGraph]

private theorem nycDag_edge_12 : nycDagMatrix 1 2 = true := by
  rw [nycDagMatrix, bAdd_eq_true_iff]
  right
  rw [bAdd_eq_true_iff]
  left
  rw [nycNMat, labelMatrix_eq_true_iff]
  simp [nycGraph]

private theorem nycDag_edge_21 : nycDagMatrix 2 1 = true := by
  rw [nycDagMatrix, bAdd_eq_true_iff]
  right
  rw [bAdd_eq_true_iff]
  right
  rw [labelMatrix_eq_true_iff]
  simp [nycGraph]

private theorem nycDag_edge_23 : nycDagMatrix 2 3 = true := by
  rw [nycDagMatrix, bAdd_eq_true_iff]
  left
  rw [nycWalkMat, labelMatrix_eq_true_iff]
  simp [nycGraph]

private theorem nycDag_no_out_3 (v : Fin (2 ^ 2)) : nycDagMatrix 3 v ≠ true := by
  intro h
  rw [nycDagMatrix, bAdd_eq_true_iff, bAdd_eq_true_iff, nycWalkMat, nycNMat,
    labelMatrix_eq_true_iff, labelMatrix_eq_true_iff, labelMatrix_eq_true_iff,
    nycGraph_edge_iff, nycGraph_edge_iff, nycGraph_edge_iff] at h
  rcases h with (⟨hbad, _, _⟩ | ⟨hbad, _, _⟩ | ⟨hbad, _, _⟩ | ⟨hbad, _, _⟩ | ⟨_, hbad, _⟩) |
    (⟨hbad, _, _⟩ | ⟨hbad, _, _⟩ | ⟨hbad, _, _⟩ | ⟨hbad, _, _⟩ | ⟨_, hbad, _⟩) |
    (⟨hbad, _, _⟩ | ⟨hbad, _, _⟩ | ⟨hbad, _, _⟩ | ⟨hbad, _, _⟩ | ⟨_, hbad, _⟩) <;>
    exact absurd hbad (by decide)

private theorem nycDag_no_in_0 (u : Fin (2 ^ 2)) : nycDagMatrix u 0 ≠ true := by
  intro h
  rw [nycDagMatrix, bAdd_eq_true_iff, bAdd_eq_true_iff, nycWalkMat, nycNMat,
    labelMatrix_eq_true_iff, labelMatrix_eq_true_iff, labelMatrix_eq_true_iff,
    nycGraph_edge_iff, nycGraph_edge_iff, nycGraph_edge_iff] at h
  rcases h with (⟨_, _, hbad⟩ | ⟨_, _, hbad⟩ | ⟨_, _, hbad⟩ | ⟨_, _, hbad⟩ | ⟨_, hbad, _⟩) |
    (⟨_, _, hbad⟩ | ⟨_, _, hbad⟩ | ⟨_, _, hbad⟩ | ⟨_, _, hbad⟩ | ⟨_, hbad, _⟩) |
    (⟨_, _, hbad⟩ | ⟨_, _, hbad⟩ | ⟨_, _, hbad⟩ | ⟨_, _, hbad⟩ | ⟨_, hbad, _⟩) <;>
    exact absurd hbad (by decide)

/-- Joint non-degenerate witness for Furman's iterative squaring, multi-vertex SCC condensation,
column-restricted closure iteration, and fused closure-product iteration
(`main.tex:256-258, 273-279, 315, 467-469`). -/
public theorem furman_scc_and_restricted_closure_witness :
    furmanIter 2 nycDagMatrix = bTransClosure nycDagMatrix ∧
    furmanIter 2 nycDagMatrix 0 3 = true ∧
    furmanIter 2 nycDagMatrix 3 0 = false ∧
    (Quotient.mk (sccSetoid nycDagMatrix) 1 = Quotient.mk (sccSetoid nycDagMatrix) 2) ∧
    sccReach nycDagMatrix (Quotient.mk (sccSetoid nycDagMatrix) 0)
      (Quotient.mk (sccSetoid nycDagMatrix) 1) ∧
    ¬ sccReach nycDagMatrix (Quotient.mk (sccSetoid nycDagMatrix) 1)
      (Quotient.mk (sccSetoid nycDagMatrix) 0) ∧
    colTransClosureIter nycDagMatrix 3 4 0 3 = true ∧
    colTransClosureIter nycDagMatrix 3 4 0 2 = false ∧
    fusedLeftTransColIter (bAdd nycNMat (labelMatrix nycGraph 2)) nycWalkMat 3 4 1 3 = true := by
  have hcard : Fintype.card (Fin (2 ^ 2)) ≤ 2 ^ 2 := by simp
  have hfurm : furmanIter 2 nycDagMatrix = bTransClosure nycDagMatrix :=
    furmanIter_eq_bTransClosure nycDagMatrix hcard
  have h03 : bTransClosure nycDagMatrix 0 3 = true := by
    rw [bTransClosure_eq_true_iff_transGen]
    have r01 : toRel nycDagMatrix 0 1 := (toRel_iff _ _ _).mpr nycDag_edge_01
    have r12 : toRel nycDagMatrix 1 2 := (toRel_iff _ _ _).mpr nycDag_edge_12
    have r23 : toRel nycDagMatrix 2 3 := (toRel_iff _ _ _).mpr nycDag_edge_23
    exact Relation.TransGen.trans (Relation.TransGen.single r01)
      (Relation.TransGen.trans (Relation.TransGen.single r12) (Relation.TransGen.single r23))
  have h30 : bTransClosure nycDagMatrix 3 0 = false := by
    cases h : bTransClosure nycDagMatrix 3 0 with
    | false => rfl
    | true =>
      exfalso
      rw [bTransClosure_eq_true_iff_transGen] at h
      have hno : ∀ y, Relation.TransGen (toRel nycDagMatrix) 3 y → False := by
        intro y hy
        induction hy with
        | single h1 => exact nycDag_no_out_3 _ ((toRel_iff _ _ _).mp h1)
        | tail _ _ ih => exact ih
      exact hno 0 h
  have hscc12 : Quotient.mk (sccSetoid nycDagMatrix) 1 =
      Quotient.mk (sccSetoid nycDagMatrix) 2 := by
    apply sccReach_antisymm
    · rw [sccReach_mk_iff]
      exact Relation.ReflTransGen.single ((toRel_iff _ _ _).mpr nycDag_edge_12)
    · rw [sccReach_mk_iff]
      exact Relation.ReflTransGen.single ((toRel_iff _ _ _).mpr nycDag_edge_21)
  have hscc01 : sccReach nycDagMatrix (Quotient.mk (sccSetoid nycDagMatrix) 0)
      (Quotient.mk (sccSetoid nycDagMatrix) 1) := by
    rw [sccReach_mk_iff]
    exact Relation.ReflTransGen.single ((toRel_iff _ _ _).mpr nycDag_edge_01)
  have hscc10 : ¬ sccReach nycDagMatrix (Quotient.mk (sccSetoid nycDagMatrix) 1)
      (Quotient.mk (sccSetoid nycDagMatrix) 0) := by
    rw [sccReach_mk_iff]
    intro h
    cases h with
    | tail _ hstep => exact nycDag_no_in_0 _ ((toRel_iff _ _ _).mp hstep)
  have hcol : colTransClosureIter nycDagMatrix 3 4 =
      colRestrict 3 (bTransClosure nycDagMatrix) :=
    colTransClosureIter_eq_colRestrict_bTransClosure nycDagMatrix 3 (by simp)
  have hcol03 : colTransClosureIter nycDagMatrix 3 4 0 3 = true := by
    rw [hcol, colRestrict_eq_true_iff]
    exact ⟨h03, rfl⟩
  have hcol02 : colTransClosureIter nycDagMatrix 3 4 0 2 = false := by
    rw [hcol]
    cases h : colRestrict 3 (bTransClosure nycDagMatrix) 0 2 with
    | false => rfl
    | true =>
      rw [colRestrict_eq_true_iff] at h
      exact absurd h.2 (by decide)
  have hfused : fusedLeftTransColIter (bAdd nycNMat (labelMatrix nycGraph 2))
      nycWalkMat 3 4 1 3 = true := by
    rw [fusedLeftTransColIter_eq _ _ 3 (by simp), colRestrict_eq_true_iff]
    refine ⟨?_, rfl⟩
    rw [bMul_eq_true_iff]
    refine ⟨2, ?_, ?_⟩
    · rw [bTransClosure_eq_true_iff_transGen]
      refine Relation.TransGen.single ((toRel_iff _ _ _).mpr ?_)
      rw [bAdd_eq_true_iff]
      left
      rw [nycNMat, labelMatrix_eq_true_iff]
      simp [nycGraph]
    · rw [nycWalkMat, labelMatrix_eq_true_iff]
      simp [nycGraph]
  exact ⟨hfurm, hfurm.symm ▸ h03, hfurm.symm ▸ h30, hscc12, hscc01, hscc10,
    hcol03, hcol02, hfused⟩

/-- Joint non-degenerate witness for canonical `K2Tree`, `queueSum`, `k2Add`, `k2Mul`,
`LazyK2Matrix`, `k2MulRestricted`, and the dual CSR/CSC baseline (`DualSparseMatrix`,
`swapViews`, `add`, `schoorPairs`, `restrictRow`) on `nycGraph`
(`main.tex:135-143, 178-279, 321-333`). -/
public theorem k2tree_and_csr_joint_witness :
    nycWalkTree.IsCanonical ∧
    nycNTree.IsCanonical ∧
    nycWalkTree ≠ .empty ∧
    nycNTree ≠ .empty ∧
    nycWalkDual.IsWellFormed ∧
    nycNDual.IsWellFormed ∧
    queueSum nycWalkTree nycNTree = K2Tree.encode (k2Add nycWalkTree nycNTree) ∧
    (k2Add nycWalkTree nycNTree).toMatrix = (nycWalkDual.add nycNDual).toMatrix ∧
    (k2Mul nycWalkTree nycNTree).toMatrix 0 2 = true ∧
    (0, 2) ∈ schoorPairs nycWalkDual nycNDual ∧
    (k2Mul nycWalkTree nycNTree).toMatrix 0 1 = false ∧
    (0, 1) ∉ schoorPairs nycWalkDual nycNDual ∧
    (LazyK2Matrix.mul ⟨nycWalkTree, true⟩ ⟨nycWalkTree, false⟩).toMatrix 1 1 = true ∧
    (k2MulRestricted (some 0) (some 2) nycWalkTree nycNTree).toMatrix 0 2 = true ∧
    nycWalkDual.swapViews.toMatrix 1 0 = true ∧
    (nycWalkDual.restrictRow 0).toMatrix 0 1 = true ∧
    (nycWalkDual.restrictRow 0).toMatrix 2 3 = false ∧
    (K2Tree.encode nycWalkTree).length = 4 * nycWalkTree.internalNodes ∧
    0 < nycWalkTree.onesCount := by
  have hcw : nycWalkTree.IsCanonical := K2Tree.ofMatrix_isCanonical nycWalkMat
  have hcn : nycNTree.IsCanonical := K2Tree.ofMatrix_isCanonical nycNMat
  have htw : nycWalkTree.toMatrix = nycWalkMat := K2Tree.toMatrix_ofMatrix nycWalkMat
  have htn : nycNTree.toMatrix = nycNMat := K2Tree.toMatrix_ofMatrix nycNMat
  have hw01 : nycWalkMat 0 1 = true := by
    rw [nycWalkMat, labelMatrix_eq_true_iff]; simp [nycGraph]
  have hn12 : nycNMat 1 2 = true := by
    rw [nycNMat, labelMatrix_eq_true_iff]; simp [nycGraph]
  have hne_w : nycWalkTree ≠ .empty := by
    intro h
    have h0 : nycWalkTree.toMatrix 0 1 = false := by
      rw [h, K2Tree.toMatrix_empty, bZero_apply]
    rw [htw, hw01] at h0
    exact absurd h0 (by decide)
  have hne_n : nycNTree ≠ .empty := by
    intro h
    have h0 : nycNTree.toMatrix 1 2 = false := by
      rw [h, K2Tree.toMatrix_empty, bZero_apply]
    rw [htn, hn12] at h0
    exact absurd h0 (by decide)
  have hdw : nycWalkDual.IsWellFormed := DualSparseMatrix.ofMatrix_isWellFormed nycWalkMat
  have hdn : nycNDual.IsWellFormed := DualSparseMatrix.ofMatrix_isWellFormed nycNMat
  have hdw_mat : nycWalkDual.toMatrix = nycWalkMat := DualSparseMatrix.toMatrix_ofMatrix nycWalkMat
  have hdn_mat : nycNDual.toMatrix = nycNMat := DualSparseMatrix.toMatrix_ofMatrix nycNMat
  have hq : queueSum nycWalkTree nycNTree = K2Tree.encode (k2Add nycWalkTree nycNTree) :=
    queueSum_eq_encode_k2Add nycWalkTree nycNTree
  have hadd_eq : (k2Add nycWalkTree nycNTree).toMatrix = (nycWalkDual.add nycNDual).toMatrix := by
    rw [toMatrix_k2Add, DualSparseMatrix.toMatrix_add hdw hdn, htw, htn, hdw_mat, hdn_mat]
  have hmul02 : bMul nycWalkMat nycNMat 0 2 = true := by
    rw [bMul_eq_true_iff]
    exact ⟨1, hw01, hn12⟩
  have hmul01 : bMul nycWalkMat nycNMat 0 1 = false := by
    cases h : bMul nycWalkMat nycNMat 0 1 with
    | false => rfl
    | true =>
      exfalso
      rw [bMul_eq_true_iff] at h
      rcases h with ⟨k, _, hk⟩
      rw [nycNMat, labelMatrix_eq_true_iff, nycGraph_edge_iff] at hk
      rcases hk with ⟨_, h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, _, h1⟩ | ⟨_, h1, _⟩ | ⟨_, h1, _⟩ <;>
        exact absurd h1 (by decide)
  have hk2mul02 : (k2Mul nycWalkTree nycNTree).toMatrix 0 2 = true := by
    rw [toMatrix_k2Mul, htw, htn]; exact hmul02
  have hsch02 : (0, 2) ∈ schoorPairs nycWalkDual nycNDual := by
    rw [mem_schoorPairs_iff hdw hdn, hdw_mat, hdn_mat]; exact hmul02
  have hk2mul01 : (k2Mul nycWalkTree nycNTree).toMatrix 0 1 = false := by
    rw [toMatrix_k2Mul, htw, htn]; exact hmul01
  have hsch01 : (0, 1) ∉ schoorPairs nycWalkDual nycNDual := by
    rw [mem_schoorPairs_iff hdw hdn, hdw_mat, hdn_mat, hmul01]
    decide
  have hlazy : (LazyK2Matrix.mul ⟨nycWalkTree, true⟩ ⟨nycWalkTree, false⟩).toMatrix 1 1 = true := by
    rw [LazyK2Matrix.toMatrix_mul, LazyK2Matrix.toMatrix_true, LazyK2Matrix.toMatrix_false, htw,
      bMul_eq_true_iff]
    exact ⟨0, by rw [Matrix.transpose_apply]; exact hw01, hw01⟩
  have hk2rest : (k2MulRestricted (some 0) (some 2) nycWalkTree nycNTree).toMatrix 0 2 = true := by
    rw [toMatrix_k2MulRestricted, optRestrict_some_some, cellRestrict_eq_true_iff, htw, htn]
    exact ⟨rfl, hmul02, rfl⟩
  have hswap : nycWalkDual.swapViews.toMatrix 1 0 = true := by
    rw [DualSparseMatrix.toMatrix_swapViews hdw, Matrix.transpose_apply, hdw_mat]
    exact hw01
  have hrr01 : (nycWalkDual.restrictRow 0).toMatrix 0 1 = true := by
    rw [DualSparseMatrix.toMatrix_restrictRow 0 hdw, rowRestrict_eq_true_iff, hdw_mat]
    exact ⟨rfl, hw01⟩
  have hrr23 : (nycWalkDual.restrictRow 0).toMatrix 2 3 = false := by
    rw [DualSparseMatrix.toMatrix_restrictRow 0 hdw]
    cases h : rowRestrict 0 nycWalkDual.toMatrix 2 3 with
    | false => rfl
    | true =>
      rw [rowRestrict_eq_true_iff] at h
      exact absurd h.1 (by decide)
  have hlen : (K2Tree.encode nycWalkTree).length = 4 * nycWalkTree.internalNodes :=
    K2Tree.length_encode nycWalkTree
  have hones : 0 < nycWalkTree.onesCount :=
    Nat.lt_of_lt_of_le (by decide) (K2Tree.one_le_onesCount hcw hne_w)
  exact ⟨hcw, hcn, hne_w, hne_n, hdw, hdn, hq, hadd_eq, hk2mul02, hsch02, hk2mul01, hsch01,
    hlazy, hk2rest, hswap, hrr01, hrr23, hlen, hones⟩

end Papers.arxiv_2307_14930
