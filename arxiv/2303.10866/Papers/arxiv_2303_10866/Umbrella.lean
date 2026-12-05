module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ajaykrishnan E S, Soumen Maity, Abhishek
   Sahu, Saket Saurabh, "An Improved Exact Algorithm for Knot-Free Vertex Deletion",
   arXiv:2303.10866, https://arxiv.org/abs/2303.10866. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_10866.Defs
public import Papers.arxiv_2303_10866.Auxiliary
public import Papers.arxiv_2303_10866.Subroutines
public import Papers.arxiv_2303_10866.BranchingBounds
public import Papers.arxiv_2303_10866.Reduction
public import Papers.arxiv_2303_10866.Algorithm
public import Papers.arxiv_2303_10866.UpperBounds
public import Papers.arxiv_2303_10866.LowerBounds
public import Papers.arxiv_2303_10866.Counterexamples

/-!
# An Improved Exact Algorithm for Knot-Free Vertex Deletion (`arXiv:2303.10866`)

Root module for the Lean 4 formalization of:
Ajaykrishnan E S, Soumen Maity, Abhishek Sahu, Saket Saurabh,
*"An Improved Exact Algorithm for Knot-Free Vertex Deletion"*, `arXiv:2303.10866`.

All declarations live in `namespace Papers.arxiv_2303_10866` and are proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), reusing `Digraph` from Mathlib
and `Cslib.BranchingVector.charSum` from `CslibFrontier.Foundations.Data.BranchingVector`.

## Modules

* `Papers.arxiv_2303_10866.Defs`: finite loopless digraphs, induced subgraphs, knots,
  knot-free vertex deletion sets, potential functions (`Definition 1`), feasible solutions
  (`Definition 2`), reachability sets `R⁻`, `R`, `R⁺`, drop function `ψ`, surviving and candidate
  sink sets `𝒮ₓ`, `𝒞ₓ`, and `Algorithm 1` (`update`).
* `Papers.arxiv_2303_10866.Auxiliary`: Proposition 1, Corollary 1, Reduction Rules 1–3,
  Proposition 2, Proposition 3, Corollary 2, and exact integer potential-drop identities.
* `Papers.arxiv_2303_10866.Subroutines`: Lemmas 1–5, sharp 2-cycle classification repairing
  Lemma 2, sequential dominance pruning `pruneDominated` repairing Lemma 4, and plain-minimal
  branching invariants.
* `Papers.arxiv_2303_10866.BranchingBounds`: Measure & Conquer `Cslib.BranchingVector.charSum`
  bounds for Subroutines 1–4 at `branchBase4 = 1098267 / 1000000` (`branchBase4 ^ 4 ≤ 1.4549`).
* `Papers.arxiv_2303_10866.Reduction`: exhaustive RR2/RR3 reduction `reduceRR23`, `KFVDResult`
  combinators, selection helpers, and Measure & Conquer list bounds.
* `Papers.arxiv_2303_10866.Algorithm`: computable `Algorithm 2` (`kfvdAlgo`), soundness,
  completeness for all minimal KFVDs, and Measure & Conquer search-tree complexity induction.
* `Papers.arxiv_2303_10866.UpperBounds`: headline running-time and enumeration upper bounds
  (`Theorem 3` and `Theorem 5`).
* `Papers.arxiv_2303_10866.LowerBounds`: disjoint-triangles lower-bound family (`Theorem 4` and
  `Theorem 6`).
* `Papers.arxiv_2303_10866.Counterexamples`: compiling counterexamples for the compiled-source
  notes in `Papers/arxiv_2303_10866/README.md` (`## Formalization Notes`) and a joint non-vacuity
  witness for the headline theorems.

## Main results

* `theorem1_exact_algorithm_bounds`: `Theorem 1` (exact `O*(1.4549^n)` algorithm and `Ω(1.4422^n)`
  worst-case lower-bound family).
* `theorem2_minimal_kfvd_bounds`: `Theorem 2` (`1.4549^n` upper bound and `3^(n/3) ≥ 1.4422^n`
  lower bound on inclusion-wise minimal KFVDs).
* `theorem3_algorithm_upper_bound`: `Theorem 3` (`Algorithm 2` exact optimality and `O*(1.4549^n)`
  leaf, node, and work bounds).
* `theorem4_algorithm_lower_bound`: `Theorem 4` (`Ω(1.4422^n)` lower bound for `Algorithm 2`).
* `theorem5_minimal_kfvd_upper_bound`: `Theorem 5` (`1.4549^n` upper bound on minimal KFVDs).
* `theorem6_minimal_kfvd_lower_bound`: `Theorem 6` (`3^k ≥ 1.4422^(3k)` minimal KFVDs on
  `disjointTriangles k`).
-/

public section

namespace Papers.arxiv_2303_10866

/-- `Theorem 1`: `Algorithm 2` (`kfvdAlgo`) solves Knot-Free Vertex Deletion exactly on every
finite loopless digraph on `n` vertices in `O*(1.4549^n)` time, and on the infinite family
`disjointTriangles k` (`n = 3 * k` vertices) explores at least `3 ^ k ≥ 1.4422 ^ n` leaves,
search-tree nodes, and computational work steps. -/
theorem theorem1_exact_algorithm_bounds.{u} :
    (∀ {V : Type u} [Fintype V] [LinearOrder V] (D : Digraph V) [Std.Irrefl D.Adj]
        [DecidableRel D.Adj],
      IsKFVD D (kfvdAlgo D).sol ∧
        (kfvdAlgo D).val = (kfvdAlgo D).sol.card ∧
        (kfvdAlgo D).val = kfvdNum D ∧
        ((kfvdAlgo D).leaves.length : ℝ) ≤ kfvdBase ^ (Fintype.card V) ∧
        ((kfvdAlgo D).nodeCount : ℝ) ≤
          (4 * (Fintype.card V : ℝ) + 1) * kfvdBase ^ (Fintype.card V) ∧
        ((kfvdAlgo D).workSteps : ℝ) ≤
          (((Fintype.card V : ℝ) + 1) ^ 4 + 1) * (4 * (Fintype.card V : ℝ) + 1) *
            kfvdBase ^ (Fintype.card V)) ∧
    (∀ k : ℕ,
      3 ^ k ≤ (kfvdAlgo (disjointTriangles k)).leaves.length ∧
        kfvdLowerBase ^ (Fintype.card (Fin (3 * k))) ≤
          ((kfvdAlgo (disjointTriangles k)).leaves.length : ℝ) ∧
        kfvdLowerBase ^ (Fintype.card (Fin (3 * k))) ≤
          ((kfvdAlgo (disjointTriangles k)).nodeCount : ℝ) ∧
        kfvdLowerBase ^ (Fintype.card (Fin (3 * k))) ≤
          ((kfvdAlgo (disjointTriangles k)).workSteps : ℝ)) :=
  ⟨fun D ↦ theorem3_algorithm_upper_bound D, theorem4_algorithm_lower_bound⟩

/-- `Theorem 2`: every finite loopless digraph on `n` vertices has at most `1.4549 ^ n`
inclusion-wise minimal knot-free vertex deletion sets, and the infinite family
`disjointTriangles k` (`n = 3 * k` vertices) has exactly `3 ^ k ≥ 1.4422 ^ n` such sets. -/
theorem theorem2_minimal_kfvd_bounds.{u} :
    (∀ {V : Type u} [Fintype V] [DecidableEq V] (D : Digraph V) [Std.Irrefl D.Adj],
      ((minimalKFVDs D).card : ℝ) ≤ kfvdBase ^ (Fintype.card V)) ∧
    (∀ k : ℕ,
      (minimalKFVDs (disjointTriangles k)).card = 3 ^ k ∧
        kfvdLowerBase ^ (Fintype.card (Fin (3 * k))) ≤
          ((minimalKFVDs (disjointTriangles k)).card : ℝ)) :=
  ⟨fun D ↦ theorem5_minimal_kfvd_upper_bound D, theorem6_minimal_kfvd_lower_bound⟩

end Papers.arxiv_2303_10866
