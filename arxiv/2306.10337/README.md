# Formalization of *Notes on "Bounds on BDD-Based Bucket Elimination''*

Lean 4 formalization of Randal E. Bryant's note *Notes on "Bounds on BDD-Based Bucket Elimination''* (`arXiv:2306.10337`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Notes on "Bounds on BDD-Based Bucket Elimination''*
- **Author(s)**: Randal E. Bryant
- **Copyright**: Copyright © 2023 Randal E. Bryant (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2306.10337 (`arXiv:2306.10337`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This package formalizes all mathematical definitions and properties from Sections 2–3 of `arXiv:2306.10337`, together with the theoretical complexity separation between single-order (`PP`, `HH`) and orthogonal (`PH`, `HP`) BDD-based bucket elimination on the direct pigeonhole encoding $\mathrm{PHP}_n$ (analyzed by Mengel, SAT 2023, and examined in Sections 1 and 4 of the note):

- **Section 2 (Two-order BDD-based bucket elimination)**: ROBDD syntax, ordering/reduction invariants, Bryant's canonicity, bucket variable $\mathrm{BVar}(u)$, existential quantification, conjunction, bucket-elimination execution (`runBucketElim`), soundness, completeness, reverse-order model reconstruction (`reconstructModel`), the bucket-skipping phenomenon ($x_1 \lor x_2$ conjoined with $\overline{x}_1 \lor x_2$), and same-order simplifications ($\mathrm{BVar}(u) = \mathrm{Var}(u)$ and root disjunction for $\exists \mathrm{Var}(u)$).
- **Section 3 (Direct $\mathrm{PHP}_n$ encoding and orthogonal orderings)**: Direct CNF encoding `phpCNF n`, exact equivalence with upstream `Cslib.Logic.PL.CNF.pigeonhole (n + 1) n`, unsatisfiability, exact $\Theta(n^3)$ clause count, the row-major (`pigeonMajorOrder`) and column-major (`holeMajorOrder`) variable orderings, and the running $n = 2$ example.
- **Theoretical separation underlying Sections 1 and 4**:
  - **Single-order exponential lower bounds (`PP` and `HH`)**: Running `runBucketElim` on `phpCNF n` with identical bucket and BDD orderings produces an intermediate ROBDD with at least $\binom{n+1}{\lfloor(n+1)/2\rfloor} \ge 2^{n+1}/(n+2)$ nodes (`PP`, $n \ge 3$) and at least $\binom{n}{\lfloor n/2\rfloor} \ge 2^n/(n+1)$ nodes (`HH`, $n \ge 2$).
  - **Orthogonal polynomial upper bounds (`PH` and `HP`)**: Running `runBucketElim` on `phpCNF n` with orthogonal bucket and BDD orderings refutes `phpCNF n` in at most $|\mathrm{PHP}_n| + n(n+1) = O(n^3)$ BDD operations while keeping every intermediate ROBDD in the trace within $2 + 32n(n+1)(n+2) = O(n^3)$ nodes for all $n \in \mathbb{N}$.
- **Experimental measurements (Section 4, Figure 1)**: The empirical clause-count plots for `pgbdd`, `kissat`, `pgpbs`, and Cook's proof in Section 4 (`fig:data:pigeonhole`) are experimental solver benchmarks rather than formal theorems, and are therefore not stated as Lean theorems.

## Module Structure

All declarations live inside `namespace Papers.arxiv_2306_10337` and are re-exported by [`Papers/arxiv_2306_10337.lean`](Papers/arxiv_2306_10337/):

| Module | Contents |
| :--- | :--- |
| `OBDD.lean` | ROBDD representation, canonicity (`eq_of_eval_eq`), `bvar`, canonical operations (`and`, `or`, `restrict`, `existsVar`, `ofClause`), cofactor size bounds, and bridge `toBranchingProgram` to `Cslib.BranchingPrograms.BranchingProgram`. |
| `BucketElimination.lean` | Two-order bucket elimination (`runBucketElim`), reverse-order model reconstruction (`reconstructModel`), soundness/completeness (`runBucketElim_isSat_iff`), operation bound (`runBucketElim_ops_le`), bucket-skipping witness (`bucketSkip_example`), and deterministic stepping lemmas. |
| `Pigeonhole.lean` | Direct `PHPₙ` encoding (`phpCNF`), upstream bridge `phpCNF_eq_relabel_pigeonhole` to `Cslib.Logic.PL.CNF.pigeonhole`, exact size formulas, `pigeonMajorOrder` / `holeMajorOrder`, running $n = 2$ checks, and the `Hole_2` typo witness (`satisfiable_phpCNF2Typo`). |
| `PHPTracePSem.lean` | Semantic functions (`holeElimFn`, `pHole0StageFn`, `pStageFn`, `pLastHoleFn`), `IsPTraceFn`, initial P-bucket layout, existential-elimination step identities, and `bvar` persistence lemmas. |
| `PHPTraceP.lean` | Exact execution trace of `pigeonMajorOrder` bucket elimination for arbitrary `bddOrder`: stage occurrence (`pBucket_stage_holeElim`) and full trace classification (`pBucket_trace_classified`). |
| `PHPTraceHSem.lean` | Semantic functions (`pigeonElimFn`, `hStageFn`), `IsHTraceFn`, initial H-bucket layout, existential-elimination step identities, and `bvar` persistence lemmas. |
| `PHPTraceH.lean` | Exact execution trace of `holeMajorOrder` bucket elimination for arbitrary `bddOrder`: stage occurrence (`hBucket_stage_pigeonElim`) and full trace classification (`hBucket_trace_classified`). |
| `SingleOrderLowerBound.lean` | Exponential ROBDD lower bounds for single-order `PP` (`pp_bucketElim_exp_lower_bound`) and `HH` (`hh_bucketElim_exp_lower_bound`). |
| `OrthogonalUpperBound.lean` | `O(n³)` ROBDD node upper bounds and combined polynomial refutation guarantees for orthogonal `PH` (`ph_bucketElim_poly_upper_bound`, `ph_bucketElim_poly_refutation`) and `HP` (`hp_bucketElim_poly_upper_bound`, `hp_bucketElim_poly_refutation`). |

## Source Correspondence

All declarations below reside in `namespace Papers.arxiv_2306_10337`:

| Source location (`main.tex`) | Mathematical statement / object | Lean declaration(s) |
| :--- | :--- | :--- |
| §2 (`main.tex:226–238`) | Ordered BDDs, $\mathrm{Var}(u)$, $\mathrm{Nodes}(u)$, root minimality under $\pi_{\mathrm{v}}$ | `OBDD`, `OBDD.IsOrdered`, `OBDD.IsReduced`, `OBDD.IsROBDD`, `OBDD.nodes`, `OBDD.var_min_of_isOrdered`, `OBDD.eq_of_eval_eq`, `OBDD.toBranchingProgram` |
| §2 (`main.tex:240–246`) | Bucket variable $\mathrm{BVar}(u)$ minimizing $\pi_{\mathrm{b}}$ over $\mathrm{Nodes}(u)$ | `OBDD.bvar`, `OBDD.bvar?`, `OBDD.bvar_spec` |
| §2 (`main.tex:248–255`) | CNF-to-bucket initialization | `BucketState`, `insertClause`, `initBuckets`, `initBuckets_spec` |
| §2 (`main.tex:256–265`) | Step 1: existential quantification strictly advances bucket ($\pi_{\mathrm{b}}(\mathrm{BVar}(v)) > \pi_{\mathrm{b}}(x_i)$) | `OBDD.existsVar`, `OBDD.bvar_existsVar_gt`, `processBucket` |
| §2 (`main.tex:266–276`) | Step 2: conjunction, unsat on $L_0$, bucket monotonicity ($\pi_{\mathrm{b}}(\mathrm{BVar}(w)) \ge \pi_{\mathrm{b}}(x_i)$), and bucket-skipping example | `OBDD.and`, `OBDD.bvar_and_ge`, `runBucketElim_unsat_sound`, `bucketSkip_example` |
| §2 (`main.tex:278–281`) | Completeness and reverse-order model reconstruction | `reconstructModel`, `reconstructModel_satisfies`, `runBucketElim_isSat_iff`, `runBucketElim_ops_le` |
| §2 (`main.tex:283–297`) | Same-order simplifications ($\mathrm{BVar}(u) = \mathrm{Var}(u)$, root disjunction for $\exists \mathrm{Var}(u)$) | `OBDD.bvar_eq_var_of_same_order`, `OBDD.existsVar_root_eq_or_children` |
| §3 (`main.tex:302–345`) | Direct $\mathrm{PHP}_n$ encoding, unsatisfiability, $\Theta(n^2)$ per hole and $\Theta(n^3)$ total clauses | `PHPVar`, `phpPigeonClause`, `phpHoleClause`, `phpHoleCNF`, `phpCNF`, `phpCNF_eq_relabel_pigeonhole`, `not_satisfiable_phpCNF`, `runBucketElim_phpCNF_unsat`, `two_mul_length_phpHoleCNF`, `two_mul_length_phpCNF`, `runBucketElim_phpCNF_ops_le` |
| §3 (`main.tex:358–384`) | Orthogonal variable orderings (pigeon-major / row-major and hole-major / column-major) and $n = 2$ sequences | `pigeonMajorOrder`, `holeMajorOrder`, `holeMajorOrder_eq_transpose`, `pigeonMajorOrder_two_seq`, `holeMajorOrder_two_seq`, `phpCNF_two_length` |
| §§1, 4 (`main.tex:181–183, 466–470`) | Exponential ROBDD lower bounds for single-order `PP` and `HH` bucket elimination on $\mathrm{PHP}_n$ | `holeElimFn_robdd_size_ge`, `pp_bucketElim_exp_lower_bound`, `pigeonElimFn_robdd_size_ge`, `hh_bucketElim_exp_lower_bound` |
| §§1, 4 (`main.tex:175–181, 470–475`) | Polynomial $O(n^3)$ ROBDD size and $O(n^3)$ operation bounds for orthogonal `PH` and `HP` bucket elimination on $\mathrm{PHP}_n$ | `card_nodes_le_of_isPTraceFn`, `ph_bucketElim_poly_upper_bound`, `ph_bucketElim_poly_refutation`, `card_nodes_le_of_isHTraceFn`, `hp_bucketElim_poly_upper_bound`, `hp_bucketElim_poly_refutation` |

## Upstream Libraries Used

- **`CslibFrontier.Logics.Propositional.CNF`** (`Cslib.Logic.PL`): `Literal`, `Clause`, `CNF`, `CNF.eval`, `CNF.Satisfiable`, `CNF.relabel`, `CNF.satisfiable_relabel`.
- **`CslibFrontier.Logics.Propositional.Pigeonhole`** (`Cslib.Logic.PL.CNF`): `pigeonClause`, `holeClause`, `pigeonhole`, `eval_pigeonhole_eq_true_iff`, `not_satisfiable_pigeonhole`.
- **`CslibFrontier.Computability.BranchingProgram.Basic`** (`Cslib.BranchingPrograms`): `BranchingProgram`, `Graph`, `Graph.toBranchingProgram`, `size_toBranchingProgram`, `eval_toBranchingProgram`.
- **`Mathlib`**: finite sets, `Fin` arithmetic, `Equiv`, binomial coefficient bounds, and order theory.

## Formalization Notes

- **Displayed `Hole_2` example (`main.tex:352–354`, `arXiv:2306.10337`)**: In the illustrative $n = 2$ display of Section 3 (`main.tex:352–354`), the three pairwise clauses for $\mathrm{Hole}_2$ are printed identically as $(\overline{p}_{2,1} \lor \overline{p}_{2,2}) \land (\overline{p}_{2,1} \lor \overline{p}_{2,2}) \land (\overline{p}_{2,1} \lor \overline{p}_{2,2})$ rather than listing the three distinct pairs $\{1,2\}$, $\{1,3\}$, and $\{2,3\}$ given by the general formula immediately above (`main.tex:342`). Taken literally, that displayed $n = 2$ formula is satisfiable (for instance, assigning pigeon 1 to hole 1 and pigeons 2 and 3 to hole 2), as witnessed under standard Lean axioms by `Papers.arxiv_2306_10337.satisfiable_phpCNF2Typo` on `Papers.arxiv_2306_10337.phpCNF2Typo`. All general results in the formalization use the general definition `phpCNF n` matching `main.tex:324, 342`.
- **Two-order bucket-processing order**: Section 2 (`main.tex:266`) leaves the choice of which two BDDs to conjoin in a bucket unspecified when $|B[x_i]| > 1$. Our executable definition `processBucket` processes buckets deterministically from head to tail (left-associatively on the bucket list, with clauses initialized in order). Soundness, completeness, operation-count bounds, and reverse-order model reconstruction hold for all formulas and orderings; the trace analyses (`PHPTraceP`, `PHPTraceH`) and the resulting exponential (`PP`, `HH`) and polynomial (`PH`, `HP`) bounds are proved directly for this deterministic `runBucketElim` execution.
