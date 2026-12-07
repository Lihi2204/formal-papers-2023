# Formalization of arXiv:2312.04010v1

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

* **Title**: *On a conjecture of transposed Poisson $n$-Lie algebras*
* **Authors**: Junyuan Huang, Xueqing Chen, Zhiqi Chen, Ming Ding
* **Source**: `arXiv:2312.04010v1` ([https://arxiv.org/abs/2312.04010](https://arxiv.org/abs/2312.04010)), math.RA (Dec 2023)
* **Verification status**: All compiled results from `main.tex` are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *On a conjecture of transposed Poisson $n$-Lie algebras*
- **Author(s)**: Junyuan Huang, Xueqing Chen, Zhiqi Chen, Ming Ding
- **Copyright**: Copyright © 2023 Junyuan Huang, Xueqing Chen, Zhiqi Chen, Ming Ding (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2312.04010 (`arXiv:2312.04010v1`, formalized from `arXiv:2312.04010v1`); arXiv math.RA (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** `AlternatingMap.TransposedPoissonNLieConjecture` (`PaperLib.Algebra.TransposedPoisson.NLie`) — Conjecture 1.1 of Bai, Bai, Guo, and Wu (2023), passed as an explicit `Prop` hypothesis/statement rather than a kernel axiom.

## Mathematical Scope

Over any field $K$ of characteristic zero and any commutative associative (not necessarily unital) $K$-algebra $L$, an $n$-Lie algebra ($n = m + 2 \ge 2$) is modeled via alternating multilinear maps $\mu : L \mathbin{[\wedge^{\mathrm{Fin}\,(m+2)}]\to_{\ell}[K]} L$ satisfying the Filippov fundamental identity (`AlternatingMap.IsNLieBracket`). A transposed Poisson $n$-Lie algebra (`AlternatingMap.IsTransposedPoissonNLie`) satisfies

$$n \cdot (h * \mu(x_1, \dots, x_n)) = \sum_{i=1}^n \mu(x_1, \dots, h * x_i, \dots, x_n).$$

Using the reusable alternating $n$-Lie and Wronskian-lift infrastructure in `PaperLib/Algebra/Lie/NLie.lean` and `PaperLib/Algebra/TransposedPoisson/NLie.lean`, together with the canonical open-conjecture predicate `AlternatingMap.TransposedPoissonNLieConjecture` for Conjecture 1.1 (the Bai--Bai--Guo--Wu lifting conjecture), the formalization proves:

* all four fundamental identities `(np1)`--`(np4)` of Theorem 2.3 (`Identities.lean`);
* the strong condition (`IsStrongTransposedPoissonNLie`), automatic strongness at $n = 2$ (Remark 2.5), and the strong difference identity Proposition 2.6 (`StrongCondition.lean`);
* common derivations (Definition 3.1) and both derivation sum identities of Lemma 3.2 (`DerivationCalculus.lean`);
* the Filippov $(n + 1)$-Lie lift Theorem 3.3 (`FilippovLiftExpand.lean`, `FilippovLift.lean`);
* the strong transposed Poisson $(n + 1)$-Lie lift Theorem 3.4, the conditional resolution of Conjecture 1.1 under the strong condition, and the unconditional $n = 2$ case (`MainTheorem.lean`);
* non-degenerate multivariate polynomial witnesses on $\mathbb{Q}[X_0, \dots, X_m]$ verifying joint satisfiability of the hypotheses and Wronskian lifting at every arity $n = m + 2 \ge 2$ (`Witnesses.lean`).

## Module and Section Mapping

| Paper Section / Result | Source Label (`main.tex`) | Lean Module & Declarations |
| :--- | :--- | :--- |
| Conjecture 1.1 (Bai--Bai--Guo--Wu) | `\label{con}` | `Papers/arxiv_2312_04010/MainTheorem.lean`: `conj1_1_statement`, `conj1_1_of_strong`, `conj1_1_arity_two` |
| Definition 2.1 ($n$-Lie algebra) | `\label{def2.2}`, `\label{(nl)}` | `Papers/arxiv_2312_04010/Identities.lean`: `def2_2_isNLieBracket` |
| Definition 2.2 (Transposed Poisson $n$-Lie algebra) | `\label{def2.3}`, `\label{(np)}` | `Papers/arxiv_2312_04010/Identities.lean`: `def2_3_isTransposedPoissonNLie` |
| Theorem 2.3(1)--(4) (Identities `(np1)`--`(np4)`) | `\label{2.4}`, `\label{(np1)}`--`\label{(np4)}` | `Papers/arxiv_2312_04010/Identities.lean`: `thm2_4_identity_np1`--`thm2_4_identity_np4` |
| Definition 2.4 (Strong condition) | `\label{def2.4}`, `\label{(strong)}` | `Papers/arxiv_2312_04010/StrongCondition.lean`: `IsStrongTransposedPoissonNLie`, `def2_4_isStrongTransposedPoissonNLie` |
| Remark 2.5 ($n = 2$ strong identity) | lines 437--439 | `Papers/arxiv_2312_04010/StrongCondition.lean`: `remark2_5_binary_strong_iff`, `remark2_5_binary_isStrong` |
| Proposition 2.6 (Strong difference identity) | `\label{2.8}`, `\label{(strong1)}` | `Papers/arxiv_2312_04010/StrongCondition.lean`: `prop2_8_strong_diff_eq` |
| Definition 3.1 (Common derivation) | `\label{der}` | `Papers/arxiv_2312_04010/DerivationCalculus.lean`: `def3_1_common_derivation` |
| Lemma 3.2(1)--(2) (Derivation sums) | `\label{3.3}`, `\label{(3.1)}`--`\label{(3.2)}` | `Papers/arxiv_2312_04010/DerivationCalculus.lean`: `lem3_3_deriv_sum_double`, `lem3_3_deriv_sum_triple` |
| Theorem 3.3 (Filippov $(n+1)$-Lie lift) | `\label{lie3.4}`, `\label{(3.3)}` | `Papers/arxiv_2312_04010/FilippovLiftExpand.lean`, `Papers/arxiv_2312_04010/FilippovLift.lean`: `wronskian_filippov_lhs_expand`, `wronskian_filippov_rhs_expand`, `thm3_4_wronskian_isNLieBracket` |
| Theorem 3.4 (Strong transposed Poisson $(n+1)$-Lie lift) | `\label{main}` | `Papers/arxiv_2312_04010/MainTheorem.lean`: `thm3_5_wronskian_isStrongTransposedPoissonNLie`, `thm3_5_wronskian_isTransposedPoissonNLie` |
| Multivariate polynomial witnesses | — | `Papers/arxiv_2312_04010/Witnesses.lean`: `mvPolyNLieBracket`, `witness_mvPoly_strong_transposed_poisson`, `witness_mvPoly_eval_ne_zero`, `witness_mvPoly_wronskianLift_ne_zero` |

## Formalization Notes

None.
