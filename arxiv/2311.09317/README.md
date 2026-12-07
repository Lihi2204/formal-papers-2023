# Connectivity threshold for superpositions of Bernoulli random graphs. II (`arXiv:2311.09317`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of Mindaugas Bloznelis, Dominykas Marma, and Rimantas Vaicekauskas, *"Connectivity threshold for superpositions of Bernoulli random graphs. II"* (`arXiv:2311.09317`, `main.tex`).

## Scope

- **Complete coverage**: All 8 compiled numbered statements in `main.tex` (Theorems 1 and 2, plus Lemmas 1–6) are formalized inside `namespace Papers.arxiv_2311_09317`, together with direct proofs of the $\lambda \to \pm\infty$ zero–one laws (which the source paper cites from a companion preprint) and joint non-vacuity witnesses for both main theorems.
- **Repaired minor source discrepancy**: Lemma 2 contains a one-constant inequality discrepancy ($\delta = 2c + 3/\varkappa$ at `main.tex:427, 452-455`) that fails for $c < -1/\varkappa$; this is documented with a counterexample and adjusted formulation ($c + 3/\varkappa$) in [Formalization Notes](#formalization-notes).

## Formalization Notes

This note records source-statement discrepancies discovered while formalizing Mindaugas Bloznelis, Dominykas Marma, and Rimantas Vaicekauskas, *"Connectivity threshold for superpositions of Bernoulli random graphs. II"* (`arXiv:2311.09317`, `main.tex`), under standard Lean axioms.

### 1. Upper Bound Constant $\delta$ in Lemma 2 (`main.tex:427, 452-455`)

- **Source location**: `main.tex`, Lemma 2 (lines `417-466`), specifically lines `427` and `452-455` (`arXiv:2311.09317`).
- **Note**: The lemma defines
  $$\delta_n = \tilde\lambda_{m,n} + \frac{2}{\tilde\varkappa} \qquad\text{and}\qquad \delta = 2c + \frac{3}{\varkappa},$$
  and writes: *"We note that $\tilde\lambda_{m,n}\to c$ and $\tilde\varkappa\to\varkappa$ implies $\delta_n\le\delta$ for sufficiently large $n$."* Because $\tilde\lambda_{m,n} \to c$ and $\tilde\varkappa \to \varkappa > 0$, one actually has $\delta_n \to c + 2/\varkappa$. Whenever $c < -1/\varkappa$, we have $c + 2/\varkappa > 2c + 3/\varkappa$, so $\delta_n \le 2c + 3/\varkappa$ fails for all sufficiently large $n$.
- **Lean counterexample**: `Papers.arxiv_2311_09317.lemma3_delta_claim_false` (in `Papers/arxiv_2311_09317/Lemma3.lean`) proves under all hypotheses of Lemma 2 and strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) that for $P = \delta_{(2,1)}$, $c = -4$, and $m(n) = \lceil n(\ln n - c)/2 \rceil$, one has $\tilde\lambda_{m,n} \to c$, $\tilde\varkappa = 2$ for $n \ge 2$, and $\neg(\forall^{\infty} n,\, \delta_n \le 2c + 3/\varkappa)$ (since $\delta_n \to -3$ whereas $2c + 3/\varkappa = -13/2$).
- **Amended formulation and downstream proofs**:
  - `Papers.arxiv_2311_09317.lemma3_truncDelta_le_repair` proves the sharp bound $\delta_n \le c + 3/\varkappa$ eventually for every $c \in \mathbb{R}$.
  - `Papers.arxiv_2311_09317.lemma3_cut_prob_pow` proves the exponential bounds (7) directly with `truncDelta n (m n) P` for every $c \in \mathbb{R}$, and `Papers.arxiv_2311_09317.lemma3_cut_prob_pow_repair` establishes the amended bound with constant $c + 3/\varkappa$.
  - Using either `truncDelta n (m n) P` directly or the repaired upper bound $\delta = c + 3/\varkappa$ preserves all downstream estimates in Lemma 3 and Theorem 1 for every $c \in \mathbb{R}$.

## Source & Attribution

- **Title**: *Connectivity threshold for superpositions of Bernoulli random graphs. II*
- **Author(s)**: Mindaugas Bloznelis, Dominykas Marma, Rimantas Vaicekauskas
- **Copyright**: Copyright © 2023 Mindaugas Bloznelis, Dominykas Marma, Rimantas Vaicekauskas (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2311.09317 (`arXiv:2311.09317v1`); arXiv math.PR (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

| Module | Contents |
|:--- |:--- |
| [`Papers.arxiv_2311_09317`](Papers/arxiv_2311_09317/) | Top-level module re-exporting all 11 submodules |
| [`Model`](Papers/arxiv_2311_09317/Model.lean) | Community affiliation graph laws, connectivity events, parameters ($\alpha$, $\varkappa$, $\tilde\varkappa$, $\lambda$, $\tilde\lambda$, $\lambda^*$), and finite-$n$ sanity check |
| [`CutInequalities`](Papers/arxiv_2311_09317/CutInequalities.lean) | Hypergeometric cut probabilities, Lemma 1 bounds, logarithmic/combinatorial inequalities, and tree edge-partition bounds |
| [`UniformIntegrability`](Papers/arxiv_2311_09317/UniformIntegrability.lean) | Slow-growth uniform integrability construction ($\phi$), truncation convergence, and cut-remainder bounds |
| [`CutBounds`](Papers/arxiv_2311_09317/CutBounds.lean) | Single-community cut-absence bounds, 1-/2-vertex non-isolation bounds, tree-edge inclusion bounds, and truncation bridges |
| [`Lemma3`](Papers/arxiv_2311_09317/Lemma3.lean) | Exponential cut-absence power bounds (Lemma 2), $\delta$ discrepancy counterexample and adjusted formulation, and non-i.i.d. cut bounds |
| [`IsolatedMoments`](Papers/arxiv_2311_09317/IsolatedMoments.lean) | Isolated-vertex $r$-tuple bounds, non-i.i.d. second-moment and $\kappa_{n,i}$ variance estimates, and $\tilde\lambda \leftrightarrow \lambda$ equivalence |
| [`IsolatedVertices`](Papers/arxiv_2311_09317/IsolatedVertices.lean) | Factorial-moment Poisson convergence (Lemmas 4 and 6) and $\lambda^*_{n,m} \to \pm\infty$ isolated-vertex / connectivity zero–one laws |
| [`TreePartition`](Papers/arxiv_2311_09317/TreePartition.lean) | Cayley tree-partition union bound (equations (15), (17), and (18)) for bounded-size connected components |
| [`SubgraphSubsetSelection`](Papers/arxiv_2311_09317/SubgraphSubsetSelection.lean) | Monotonicity of connectivity under community subsampling and finite-subset discrepancy selection ($\lambda^*_{n,m} \to -\infty$) |
| [`Components`](Papers/arxiv_2311_09317/Components.lean) | Slow-growth cutoff ($\varphi_n$), intermediate-size component vanishing (Lemmas 3 and 5), and critical $\lambda \to c$ connectivity limits |
| [`MainTheorems`](Papers/arxiv_2311_09317/MainTheorems.lean) | Full three-regime thresholds `theorem1` (Theorem 1) and `theorem2` (Theorem 2), plus joint non-vacuity witnesses |

## Source-to-Lean Correspondence

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2311_09317` | Status |
|:--- |:--- |:--- |
| Theorem 1 (eq. (1), L148–180) | `theorem1_subcritical`, `theorem1_critical`, `theorem1_supercritical`, `theorem1`, `theorem1_nonvacuous_witness` | Formalized under standard Lean axioms |
| Theorem 2 (eq. (4), L231–272) | `theorem2_subcritical`, `theorem2_critical`, `theorem2_supercritical`, `theorem2`, `theorem2_nonvacuous_witness` | Formalized under standard Lean axioms |
| Lemma 1 (eqs. (5)–(6), L380–398) | `cutProbFormula_le_one_sub_two_mul`, `cutProbFormula_le_one_sub_mul_degreeProb`, `cutProbFormula_le_one_sub_mul_div` | Formalized under standard Lean axioms |
| Lemma 2 (eq. (7), L417–466) | `lemma3_hat_q_bound`, `lemma3_cut_prob_pow`, `lemma3_cut_prob_pow_sub_k`, `lemma3_delta_claim_false`, `lemma3_truncDelta_le_repair`, `lemma3_cut_prob_pow_repair` | Discrepancy in $\delta = 2c + 3/\varkappa$ repaired (`## Formalization Notes`) |
| Lemma 3 (eq. (9), L470–893) | `lemma1_trunc`, `lemma1` | Formalized under standard Lean axioms |
| Lemma 4 (L896–1113) | `lemma2_factorialMoment`, `lemma2`, `lemma2_eq_zero` | Formalized under standard Lean axioms |
| Lemma 5 (eq. (28), L1259–1641) | `lemma1_star` | Formalized under standard Lean axioms |
| Lemma 6 (L1644–1761) | `lemma2_star_factorialMoment`, `lemma2_star`, `lemma2_star_eq_zero` | Formalized under standard Lean axioms |

## Verification

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2311_09317
lake exe axioms --module Papers.arxiv_2311_09317
```
