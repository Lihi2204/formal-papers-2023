# Diameters of Symmetric and Lifted Simple Exclusion Models

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Xusheng Zhang and Werner Krauth, *"Diameters of symmetric and lifted simple exclusion models"* (`arXiv:2311.17346v1`).

## Formalization Notes

1. **Domain of Conjecture 1 (Section 2.2, `LTASEPDiameterArxiv.tex:702-723`)**:
   - **Note**: In `arXiv:2311.17346v1`, Conjecture 1 is stated *"For $N < L$"* with diameter $d^{\textsc{l-T}}_{N,L} = N(L - N) + 2N - 3$ realized uniquely (up to translation) by the canonical packed configurations $A$ and $B$. For $N = 1$ ($1 < L$, where the lifted TASEP state space is non-empty with one active particle, e.g., $N = 1, L = 3$), the particle moves deterministically one site clockwise at every forward or pullback step, so the diameter is $L - 1$ rather than $1 \cdot (L - 1) + 2 \cdot 1 - 3 = L - 2$, and configuration $B$ places the pointer at site $L - 1$ and another particle at site $L$, requiring $N \ge 2$.
   - **Lean counterexample**: Proved in `Papers/arxiv-2311.17346/LiftedTasepLower.lean` (`not_liftedTasep_conjecture_at_one_three` and `not_liftedTasep_conjecture_at_one`, derived from `liftedTasep_one_diam`): for $N = 1$ and $L = 3$, `(liftedTasepDigraph 1 3).diam = 2 ≠ 1`, giving a counterexample to the unguarded `0 < N → N < L` reading of the conjecture.
   - **Formalized statement**: `Papers.arxiv_2311_17346.LiftedTasepDiameterConjecture` and `Papers.arxiv_2311_17346.diam_liftedTasep_eq_of_conjecture` carry the hypothesis `2 ≤ N` alongside `N < L` (matching Table 2, where $2 \le N$).

2. **One-sided upper bound in Theorem 2 (Section 2.2, `LTASEPDiameterArxiv.tex:754-763`)**:
   - **Note**: Theorem 2 in `arXiv:2311.17346v1` is written with `=` as $d^{\textsc{l-T}}_{N,L} = N(2L - N) + \mathcal{O}(L)$ (with $\mathcal{O}(L)$ independent of $N$), while the four-stage proof establishes an upper bound on the diameter (a literal two-sided equality would contradict Conjecture 1, which posits $d^{\textsc{l-T}}_{N,L} = N(L - N) + 2N - 3$).
   - **Formalized statement**: `Papers.arxiv_2311_17346.liftedTasep_diam_upper_linear` formalizes the proved one-sided upper bound `∃ C : ℕ, ∀ {N L : ℕ}, 0 < N → N < L → (liftedTasepDigraph N L).IsStronglyConnected ∧ (liftedTasepDigraph N L).diam ≤ N * (2 * L - N) + C * L` (with explicit constant `C = 7`, matching `liftedTasep_diam_le`), alongside the two-sided bounds `N * (L - N) + 2 * N - 3 ≤ diam ≤ N * (2 * L - N) + 7 * L` for `2 ≤ N < L` in `Papers.arxiv_2311_17346.liftedTasep_diam_bounds`.

## Source & Attribution

- **Title**: *Diameters of symmetric and lifted simple exclusion models*
- **Author(s)**: Xusheng Zhang, Werner Krauth
- **Copyright**: Copyright © 2023 Xusheng Zhang, Werner Krauth (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2311.17346 (`arXiv:2311.17346v1`); DOI: https://doi.org/10.1007/s10955-024-03312-w; J Stat Phys 191, 103 (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All formalized definitions, lemmas, and theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.
- Conjecture 1 (`conj:TASEP`, `equ:LTASEPFamousFormula`) is stated in `arXiv:2311.17346v1` for `N < L`, whereas for `N = 1` and `L ≥ 2` the diameter is `L - 1` (not `L - 2`) and `B` (`equ:ABDefinition`) requires at least two particles; see `## Formalization Notes`. Accordingly, `Papers.arxiv_2311_17346.LiftedTasepDiameterConjecture` carries `2 ≤ N < L`, alongside the conditional formula `Papers.arxiv_2311_17346.diam_liftedTasep_eq_of_conjecture` and the `N = 1` disproof `Papers.arxiv_2311_17346.not_liftedTasep_conjecture_at_one`.
- The diameter lower bound on total variation mixing time (`diam / 2 ≤ t_mix`, Section 2) is proved for reversible Markov chains (`Papers.arxiv_2311_17346.diam_le_two_mul_mixingTime_of_isReversibleMeasure`) and specialized to hard-wall and periodic SSEP (`Papers.arxiv_2311_17346.ssepHardWall_diam_le_two_mul_mixingTime`, `Papers.arxiv_2311_17346.ssepPeriodic_diam_le_two_mul_mixingTime`, and unconditionally for lazy SSEP).

## Source-to-Lean Mapping

| Paper Section / Result | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Sec. 1 (`sec:ExclusionModels`): SSEP, TASEP, lifted TASEP, height representation, double stochasticity, `α`-independence | `Papers.arxiv_2311_17346.Models` | `SsepConfig`, `heightRep`, `ssepHardWallGraph`, `ssepPeriodicGraph`, `tasepDigraph`, `LiftedTasepConfig`, `forwardStep`, `pullbackStep`, `liftedTasepDigraph`, `liftedTasepMatrix_mem_doublyStochastic`, `liftedTasepKernel_invariant_count`, `liftedTasepKernel_pos_iff_adj` |
| Sec. 2 (`sec:Diameter`): lifted-chain bound, `α = 0` non-irreducibility | `Papers.arxiv_2311_17346.Models` | `digraph_ediam_le_of_surjective`, `digraph_diam_le_of_surjective`, `tasep_diam_le_liftedTasep_diam`, `exists_liftedTasep_alpha_zero_not_stronglyConnected` |
| Sec. 1–2: SSEP/TASEP Markov chains & `diam ≤ 2 * mixingTime` lower bound | `Papers.arxiv_2311_17346.MixingLower` | `diam_le_two_mul_mixingTime_of_isReversibleMeasure`, `ssepHardWallMatrix`, `ssepPeriodicMatrix`, `tasepMatrix`, `ssepHardWall_diam_le_two_mul_mixingTime`, `ssepPeriodic_diam_le_two_mul_mixingTime`, `ssepHardWall_lazyChain_diam_le_two_mul_mixingTime`, `ssepPeriodic_lazyChain_diam_le_two_mul_mixingTime` |
| Sec. 2.1, Lemma 1 (`lem:SSEPmovex2y`), Lemma 2 (`lem:interval`), arc-splitting bound | `Papers.arxiv_2311_17346.SsepUpper` | `exists_flexible_particle`, `exists_ssepHardWall_walk`, `ssepHardWall_dist_le_sum_abs`, `ssepPeriodic_dist_le_sum_abs`, `ssepHardWallGraph_diam_le`, `ssepPeriodicGraph_diam_le`, `exists_periodicArc_eq_card`, `exists_periodicInterval_eq_card`, `ssepPeriodic_dist_le_add_of_periodicArc` |
| Sec. 2.1, Theorem 1 (`thm:diamSSEP`, `equ:SSEPHardWall`, `equ:SSEPPeriodic`), Remark 1, Table 1 (`tab:DiameterSSEP`) | `Papers.arxiv_2311_17346.SsepDiameter` | `ssepHardWallGraph_diam`, `ssepPeriodicGraph_diam`, `ssep_diameters`, `ssep_diameters_ceil`, `ssepPeriodicWitnessWalk`, `table1_ssep_diam_verification` |
| Sec. 2.2, Conjecture 1 (`conj:TASEP`), Lemma 3 (`lem:moveA2B`), `N = 1` cycle & counterexample | `Papers.arxiv_2311_17346.LiftedTasepLower` | `configA`, `configB`, `configB'`, `LiftedTasepDiameterConjecture`, `diam_liftedTasep_eq_of_conjecture`, `liftedTasep_dist_configA_configB`, `liftedTasep_one_diam`, `not_liftedTasep_conjecture_at_one`, `liftedTasep_dist_configA_configB_two_three` |
| Sec. 2.2, Theorem 2 (`thm:LT`), Stages 1–2 | `Papers.arxiv_2311_17346.LiftedTasepStages` | `edist_le_shiftLiftedTasep`, `edist_to_configB'_le`, `edist_configB'_to_configA_le`, `edist_configB'_to_configA_shift_le` |
| Sec. 2.2, Theorem 2 (`thm:LT`), Stages 3–4 & `N = 5, L = 8` witness | `Papers.arxiv_2311_17346.LiftedTasepAncestor` | `exists_ancestor_backmost_active`, `edist_to_ancestor_le`, `liftedTasep_ancestor_witness_five_eight` |
| Sec. 2.2, Theorem 2 (`thm:LT`, `equ:LiftedBound`) & Table 2 (`tab:DiameterLTASEP`) | `Papers.arxiv_2311_17346.LiftedTasepUpper` | `liftedTasep_edist_le`, `liftedTasep_isStronglyConnected`, `liftedTasep_diam_le`, `liftedTasep_diam_upper_linear`, `liftedTasep_diam_bounds`, `table2_liftedTasep_dist_AB_verification` |

## Building

```bash
lake build
```
