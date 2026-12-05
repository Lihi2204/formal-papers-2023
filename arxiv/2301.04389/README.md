# Generalized Version of the Lions-Type Lemma

Lean 4 formalization of the main theorem and proof in **Magdalena Chmara**, *Generalized version of the Lions-type lemma* (`arXiv:2301.04389`).

## Formalization Notes

The following two statement discrepancies were identified in the compiled LaTeX source (`GenVerLioLe.tex`) of Magdalena Chmara, *Generalized version of the Lions-type lemma* (`arXiv:2301.04389`, posted 2023-01-11).

### 1. Missing Non-Dispersion / Local-to-Global Concentration Hypothesis on Intermediate Level Sets

- **Source location**: `arXiv:2301.04389`, Section 2, Theorem `thm:lions` and its proof (`GenVerLioLe.tex`, lines 243–260 and lines 295–315).
- **Note**: Theorem `thm:lions` assumes only that $u_k : \mathbb{R}^N \to \mathbb{R}^n$ are Lebesgue-measurable functions with $\sup_k \int_{\mathbb{R}^N} \Phi_1(u_k) < \infty$, $\sup_k \int_{\mathbb{R}^N} \Phi_2(u_k) < \infty$, and
  $$\lim_{k \to \infty} \sup_{y \in \mathbb{R}^N} \int_{B_r(y)} \Phi_1(u_k) = 0$$
  for some $r > 0$, without any gradient/Sobolev regularity or tightness hypothesis on $\{u_k\}$. In the proof (lines 298–303), the author assumes for contradiction that $|B_k| \to L > 0$ along a subsequence and infers that there exist a fixed center $y_0 \in \mathbb{R}^N$ and $\sigma > 0$ such that $|B_k \cap B_r(y_0)| \ge \sigma > 0$. This inference does not hold: $|B_k|$ can remain constant while $B_k$ escapes to infinity (e.g., $B_k = [k, k+1)$) or splits into $k$ separated intervals of length $1/k$ so that $\sup_{y \in \mathbb{R}^N} |B_k \cap B_r(y)| \to 0$ even though $|B_k| = 1$. Consequently, the unamended conclusion $\lim_{k\to\infty} \int_{\mathbb{R}^N} \Psi(u_k) = 0$ is false.
- **Lean counterexample**: `Papers.arxiv_2301_04389.counterexample_non_dispersion` (`Papers/arxiv_2301_04389/Counterexamples.lean`) constructs smooth radial N-functions $\Phi_1(v) = \|v\|^2$, $\Phi_2(v) = \|v\|^6$, $\Psi(v) = \|v\|^4$ on $\mathbb{R}^1$ ($N = 1, n = 1$) and $u_k(x) = e_1 \mathbf{1}_{\bigcup_{j=0}^k [j, j + 1/(k+1))}(x_0)$, verifying every hypothesis of Theorem `thm:lions` (including $\int_{\mathbb{R}} \Phi_1(u_k) = \int_{\mathbb{R}} \Phi_2(u_k) = 1$ and $\lim_{k\to\infty} \sup_{y \in \mathbb{R}} \int_{B_r(y)} \Phi_1(u_k) = 0$ for every $r > 0$), while $\int_{\mathbb{R}} \Psi(u_k) = 1$ for all $k$.
- **Amended statements**: `Papers.arxiv_2301_04389.lions_lemma_of_tight` (adding tightness `IsMidLevelTight` of the intermediate level sets $B_k$), `Papers.arxiv_2301_04389.lions_lemma_of_local_poincare` (adding a local superlinear ball interpolation bound `HasLocalBallInterpolation` on $B_r(y)$ without spatial tightness on $\mathbb{R}^N$), and `Papers.arxiv_2301_04389.lions_lemma_repaired` (`Papers/arxiv_2301_04389/MainTheorem.lean`).

### 2. Missing Continuity / Annulus-Boundedness Hypothesis on $\Phi_1$ and $\Psi$

- **Source location**: `arXiv:2301.04389`, Section 2, Theorem `thm:lions` (`GenVerLioLe.tex`, line 244 and line 306).
- **Note**: Line 244 assumes only that $\Phi_1, \Phi_2, \Psi : \mathbb{R}^n \to [0, \infty)$ are Lebesgue-measurable functions vanishing only at $0$, without continuity or local boundedness on compact annuli $\{\delta \le \|v\| \le T\}$. Line 306 then defines
  $$C_\Psi = \max_{\delta \le |v| \le T} \Psi(v), \qquad c_\Phi = \min_{\delta \le |v| \le T} \Phi_1(v)$$
  and divides by $c_\Phi$ on lines 329–333. For general measurable functions vanishing only at $0$, $\inf_{\delta \le \|v\| \le T} \Phi_1(v)$ can be $0$ and $\sup_{\delta \le \|v\| \le T} \Psi(v)$ can be $+\infty$, falsifying the theorem even for sequences supported on a fixed bounded interval.
- **Lean counterexample**: `Papers.arxiv_2301_04389.counterexample_measurability_annulus` (`Papers/arxiv_2301_04389/Counterexamples.lean`) constructs Borel-measurable functions $\Phi_1, \Phi_2, \Psi : \mathbb{R}^1 \to [0, \infty)$ vanishing only at $0$ and satisfying $(\Psi_1)$ and $(\Psi_2)$ with $\Phi_1(v) = |\|v\| - 2|$ near $\|v\| = 2$, together with $u_k(x) = (2 + \frac{1}{k+1}) e_1 \mathbf{1}_{[0, 1)}(x_0)$ supported on $[0, 1)$ (so tightness `IsMidLevelTight` also holds), satisfying $\int_{\mathbb{R}} \Phi_1(u_k) \le 1$, $\int_{\mathbb{R}} \Phi_2(u_k) \le 3$, and $\lim_{k\to\infty} \sup_{y \in \mathbb{R}} \int_{B_r(y)} \Phi_1(u_k) = 0$ for every $r > 0$, while $\int_{\mathbb{R}} \Psi(u_k) = 1$ for all $k$.
- **Amended statements**: `Papers.arxiv_2301_04389.HasAnnulusBounds`, `Papers.arxiv_2301_04389.hasAnnulusBounds_of_continuous` (`Papers/arxiv_2301_04389/Defs.lean`), and `Papers.arxiv_2301_04389.lions_lemma_of_continuous_tight` (`Papers/arxiv_2301_04389/MainTheorem.lean`).

## Source & Attribution

- **Title**: *Generalized version of the Lions-type lemma*
- **Author(s)**: Magdalena Chmara (Department of Technical Physics and Applied Mathematics, Gdańsk University of Technology)
- **Copyright**: Copyright © 2023 Magdalena Chmara (retained under CC BY 4.0).
- **Source**: [https://arxiv.org/abs/2301.04389](https://arxiv.org/abs/2301.04389) (`arXiv:2301.04389`, posted 2023-01-11; `math.AP`)
- **Source Paper License**: Creative Commons Attribution 4.0 International ([CC BY 4.0](https://creativecommons.org/licenses/by/4.0/); full legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2301_04389.lean` and `Papers/arxiv_2301_04389/*.lean`) and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original author or copyright holder is implied.

## Mathematical Scope

All formalized definitions, level-set estimates, Euclidean covering bounds, repaired main theorems, and counterexamples are proved in **Lean under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external axioms or unproven conjecture assumptions.

- **Formalized analytical content**:
  - Canonical `EuclideanSpace ℝ (Fin N)` and `EuclideanSpace ℝ (Fin n)` formulations of the subcriticality conditions $(\Psi_1)$ and $(\Psi_2)$, Lions-type local vanishing on balls $B_r(y)$, and the three-way level-set decomposition $\mathbb{R}^N = A_k \sqcup B_k \sqcup C_k$ (`Papers.arxiv_2301_04389.Defs`).
  - Quantitative $\varepsilon / 3$ integral bounds on the small-norm region $A_k = \{\|u_k\| \le \delta\}$ and large-norm region $C_k = \{\|u_k\| \ge T\}$, Chebyshev/annulus bounds on the intermediate region $B_k = \{\delta < \|u_k\| < T\}$, uniform local vanishing of $|B_k \cap B_r(y)|$, finite ball subcovers of closed balls, and an explicit countable lattice covering of $\mathbb{R}^N$ by $r$-balls with uniform overlap multiplicity $(2N + 4)^N$ (`Papers.arxiv_2301_04389.LevelEstimates`).
  - Sharp amended forms of Theorem `thm:lions` (`lions_lemma_of_tight`, `lions_lemma_of_continuous_tight`, `lions_lemma_of_bounded_support`, `lions_lemma_of_local_poincare`, and `lions_lemma_repaired`) covering both spatially tight sequences and unbounded sequences with local ball interpolation, together with a concrete non-vacuous witness (`lions_lemma_nonvacuous_witness`) on $\mathbb{R}^1$ (`Papers.arxiv_2301_04389.MainTheorem`).
  - Explicit counterexamples on $\mathbb{R}^1$ (`counterexample_non_dispersion` and `counterexample_measurability_annulus`) demonstrating why the unamended statement of Theorem `thm:lions` requires both annulus bounds (`HasAnnulusBounds` / continuity) and a non-dispersion or local interpolation hypothesis (`Papers.arxiv_2301_04389.Counterexamples`).
- **Scope notes**:
  - Historical Lions-type results from external references cited in Section 1 (Costa 2007, Alves–Figueiredo–Santos 2014, Alves–Carvalho 2022) serve as background motivation in the source introduction and are not re-axiomatized; the paper's original result in Section 2 (`thm:lions`) is formalized completely with its sharp amended hypotheses and counterexamples.

## Section-to-Module Mapping

| Source Location (`arXiv:2301.04389`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Umbrella export | `Papers/arxiv_2301_04389.lean` | Re-exports all four modules below |
| §2 Theorem `thm:lions` (`GenVerLioLe.tex`, lines 243–285) | `Papers/arxiv_2301_04389/Defs.lean` | `IsVanishingOnlyAtZero`, `IsSubcriticalAtZero`, `IsSubcriticalAtInfty`, `IsLocallyVanishing`, `HasAnnulusBounds`, `IsMidLevelTight`, `HasLocalBallInterpolation`, `smallLevelSet`, `midLevelSet`, `largeLevelSet`, `integral_eq_add_midLevelSet_add_largeLevelSet`, `hasAnnulusBounds_of_continuous` |
| §2 Proof of `thm:lions` (`GenVerLioLe.tex`, lines 265–335) | `Papers/arxiv_2301_04389/LevelEstimates.lean` | `integral_smallLevelSet_le`, `integral_largeLevelSet_le`, `measureReal_subset_midLevelSet_le`, `integral_midLevelSet_le`, `tendsto_sup_ball_measureReal_midLevelSet`, `exists_finite_ball_cover_closedBall`, `gridCenter`, `integral_le_tsum_ball_gridCenter`, `tsum_ball_gridCenter_le` |
| §2 Theorem `thm:lions` amended statements & witness | `Papers/arxiv_2301_04389/MainTheorem.lean` | `lions_lemma_of_tight`, `lions_lemma_of_continuous_tight`, `lions_lemma_of_bounded_support`, `lions_lemma_of_local_poincare`, `lions_lemma_repaired`, `lions_lemma_nonvacuous_witness` |
| §2 Theorem `thm:lions` counterexamples | `Papers/arxiv_2301_04389/Counterexamples.lean` | `counterexample_non_dispersion`, `counterexample_measurability_annulus` |

See `## Formalization Notes` for detailed formalization notes and statement discrepancies in `arXiv:2301.04389`.
