# Local Search For SMT On Linear and Multilinear Real Arithmetic (`arXiv:2303.06676`)

Lean 4 (`v4.36.0`) formalization of the mathematical definitions, structural theorems, candidate
selection rules, tie-breaking mechanism, PAWS clause-weighting invariants, Algorithm 1 (`LS-real`),
and worked examples from Sections 2–5 of Bohan Li and Shaowei Cai, *Local Search For SMT On Linear
and Multilinear Real Arithmetic* (`arXiv:2303.06676`). All declarations live in
`namespace Papers.arxiv_2303_06676` and are proved unconditionally under standard Lean axioms.

Section 6 of the paper (`main.tex:434-639`) reports empirical SMT-LIB runtime and ablation
benchmarks; it contains no mathematical claims to formalize.

## Source & Attribution

- **Title**: *Local Search For SMT On Linear and Multilinear Real Arithmetic*
- **Author(s)**: Bohan Li, Shaowei Cai
- **Copyright**: Copyright © 2023 Bohan Li, Shaowei Cai (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2303.06676 (`arXiv:2303.06676`, version `v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Main Results

| Source item (`main.tex`) | Lean declaration(s) |
| :--- | :--- |
| §2.1 Polynomials, atomic constraints, SMT(LRA/MRA) (`main.tex:124-158`, Def. 1) | `IsLinearPoly`, `IsMultilinearPoly`, `isLinearPoly_imp_isMultilinearPoly`, `Atom`, `Literal`, `Clause`, `Formula`, `Assignment`, `Formula.isLRA_imp_isMRA`, `holds_ofPropositionalCNF_iff` |
| §2.2 Cost, critical move, score, make value (`main.tex:165-187`, Defs. 2–3) | `weightedCost`, `unweightedCost`, `weightedCost_eq_zero_iff`, `make`, `score`, `IsDecreasing`, `isDecreasing_iff`, `score_eq_weightedMake_sub_weightedBreak`, `score_literal_discrepancy` |
| §3.1 Multilinear affine specialization & threshold behavior (`main.tex:204, 208`) | `polySlope`, `polyIntercept`, `evalReal_update_eq_affine`, `criticalMove_satisfies_nonstrict`, `strict_literal_no_threshold` |
| §3.1 Satisfying domains `SD_l`, `SD_c`, bounds `UB`, `LB` (`main.tex:216-223`, Def. 4) | `InfSign`, `InfBound`, `lowerRay`, `upperRay`, `litSatDomain`, `clauseSatDomain`, `clauseUB`, `clauseLB`, `clauseSatDomain_eq_rays`, `clauseUB_lt_current`, `current_lt_clauseLB` |
| §3.2 Bound separation (Footnote 1, `main.tex:263`) | `sortedUBs_strictMono`, `sortedLBs_strictAnti`, `maxUB_lt_minLB` |
| §3.2 Interval partition `IP(x)`, equi-make constancy & maximality (`main.tex:237-239, 265-278`, Def. 5) | `IsEquiMakeInterval`, `IsMaximalEquiMakeInterval`, `intervalPartition`, `partitionSet_nonempty`, `partitionSet_ordConnected`, `partitionSet_pairwiseDisjoint`, `partitionSet_covers`, `intervalPartition_equiMake`, `make_middleInterval_eq_zero`, `make_upperInterval_pos`, `make_lowerInterval_pos`, `partitionSet_maximalEquiMake` |
| §3.3 Candidate values: threshold, midpoint, integer, Farey mediant (`main.tex:317-332`) | `threshold_mem_upperInterval`, `threshold_mem_lowerInterval`, `midpoint_mem_upperInterval`, `midpoint_mem_lowerInterval`, `mediant_mem_Ioo`, `ratMediant_mem_Ioo`, `ratMediant_den_le`, `upperOpenCandidate_mem_Ioo`, `lowerOpenCandidate_mem_Ioo`, `unbounded_upperInt_mem`, `unbounded_lowerInt_mem`, `candidate_make_pos_and_eq` |
| §4 Tie-breaking Selection Rules (`main.tex:364-365`) | `selectionKey`, `PreferOp`, `preferOp_refl`, `preferOp_trans`, `preferOp_total`, `preferOp_score_ge`, `preferOp_den_le_of_score_eq`, `preferOp_abs_le_of_score_den_eq`, `selectBestOp_mem`, `selectBestOp_prefer`, `selectBestOp_max_score` |
| §5.1–5.2 Mode thresholds, PAWS weighting & Algorithm 1 `LS-real` (`main.tex:384-431`) | `literalProportions_sum_eq_one`, `pawsUpdate_valid`, `pawsIncrease_weightedCost`, `pawsSmooth_weightedCost_eq`, `isIntervalBasedOp_make_pos`, `lsRealMode`, `lsRealMode_sound`, `lsRealStep_validWeights`, `lsRealStep_decreasing_cost_lt`, `lsRealStep_localOpt_make_pos` |
| Examples 1–4 & multilinear witness (`main.tex:141-148, 226-228, 244-247, 297-308`) | `example1_verified`, `example2_verified`, `example3_verified`, `example4_verified`, `multilinear_nonvacuity_and_lsReal_witness` |

## Formalization Notes

1. **Score sign convention (`main.tex:180-181`, `arXiv:2303.06676`)**: Section 2.2 defines
   `cost(α)` as the number (or total weight) of falsified clauses (`main.tex:165`), prints
   `score(op) = cost(α') - cost(α)` (`main.tex:180`), calls `op` *decreasing* when `score(op) > 0`
   (`main.tex:181`), and selects the operation with the *greatest* `score` (`main.tex:364`).
   Under the literal expression `cost(α') - cost(α)`, a move reducing `cost` from `1` to `0` has
   score `-1 < 0`, whereas a move increasing `cost` from `0` to `1` has score `+1 > 0` (witnessed
   by `Papers.arxiv_2303_06676.score_literal_discrepancy`). We formalize the intended sign
   `score(op) = cost(α) - cost(α')`, under which `score(op) > 0 ↔ cost(α') < cost(α)`
   (`isDecreasing_iff`) and `score = weightedMake - weightedBreak`
   (`score_eq_weightedMake_sub_weightedBreak`).
2. **Positive equality constraints vs. ray-based satisfying domains (`main.tex:133, 222, 276`,
   `arXiv:2303.06676`)**: Definition 1 (`main.tex:133`) allows polynomial equalities `=` among
   atomic constraints, while Section 3.1 (`main.tex:208, 222`) decomposes `SD_c(x, c)` into lower
   rays `(-∞, u]` and upper rays `[l, ∞)`, and Section 3.2 (`main.tex:267, 276`) builds the
   equi-make partition `IP(x)` exclusively from those rays. For a falsified positive equality
   clause such as `(x = 5)` at `α(x) = 0`, `SD_c(x, c) = {5}` is a singleton rather than a union
   of rays (`Papers.arxiv_2303_06676.equality_not_ray_counterexample`), so the ray-based
   `IP(x)` collapses to `ℝ` on which `make` takes both `0` and `1`
   (`Papers.arxiv_2303_06676.equality_clause_breaks_ray_partition`). We prove the exact
   singleton characterization for positive equalities (`litSatDomain_eq_singleton`) and state the
   ray-decomposition and `IP(x)` equi-make partition theorems under `Formula.IsRayFormula`
   (allowing all four inequalities `<, ≤, >, ≥`, their negations, negated equalities `≠`, and
   propositional literals).

## Representation Notes

- **Symbolic infinitesimal endpoints (`main.tex:150, 223, 263`)**: Rather than introducing
  nonstandard real infinitesimals for `δ` in `(-∞, u' - δ]` and `[l' + δ, ∞)`, endpoints are
  encoded in the lexicographically ordered type `InfBound = ℝ ×ₗ {-δ, 0, +δ}` (`Defs.lean`).
  This faithfully represents both open and closed real rays in `ℝ` and makes Footnote 1
  (`UBⁿ(x) < α(x) < LBᵐ(x)`, `maxUB_lt_minLB`) hold strictly even for adjacent strict bounds
  such as `x < 0` and `x > 0` at `α(x) = 0`.

## Module Structure

- `Papers/arxiv_2303_06676.lean`: umbrella re-export module.
- `Papers/arxiv_2303_06676/Defs.lean`: polynomial predicates, SMT(RA) syntax/semantics, bridge
  to `Cslib.Logic.PL.CNF`, local-search cost/make/score definitions, and `InfBound`.
- `Papers/arxiv_2303_06676/SatisfyingDomain.lean`: multilinear affine specialization, critical
  move threshold theorems, `SD_l`/`SD_c`, and `UB`/`LB` ray decomposition.
- `Papers/arxiv_2303_06676/EquiMakePartition.lean`: sorted bounds, `IP(x)` partition theorems,
  equi-make constancy and maximality, and Section 3.3 candidate-value soundness.
- `Papers/arxiv_2303_06676/Algorithm.lean`: Selection Rules total preorder, mode-switching
  proportions, PAWS clause-weighting invariants, and Algorithm 1 (`LS-real`) verification.
- `Papers/arxiv_2303_06676/Examples.lean`: verified paper Examples 1–4 and joint non-vacuity /
  Algorithm 1 execution witness on a non-linear multilinear formula.
