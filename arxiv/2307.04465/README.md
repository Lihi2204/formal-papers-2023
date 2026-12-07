# Tropical Convexity in Location Problems (`arXiv:2307.04465v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Andrei Comăneci, *Tropical convexity in location problems* (`arXiv:2307.04465v1`, `main.tex`).

## Scope

- **Verification status**: Every compiled definition, lemma, proposition, theorem, corollary, example, and diagram-defined construction in `main.tex` (Sections 2–7 and Appendix A) is formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Formalization notes**: Three statements in `arXiv:2307.04465v1` require mild additional hypotheses (boundary membership or closedness in Proposition 6, non-plateau interior sublevel equality in Theorem 17, and the sharp threshold $\lambda \in (0, 1/(n - 1))$ in Appendix A); see `## Formalization Notes` for the compiling counterexamples and sharp amended theorems.

## Module Map

### Paper Formalization (`Papers/arxiv_2307_04465/`)

- [`StarConvex.lean`](Papers/arxiv_2307_04465/StarConvex.lean): Geodesic segment $\min$-tropical vertices (`Remark 2`), strict $\min$-tropical convexity (`Definition 4`, `Remark 5`, `Proposition 6`), and (strict) $\triangle$-star-convex sets (`Definition 7`, `Proposition 8`, `Example 9`, `Proposition 10`, `Remark 11`, `Lemma 12`).
- [`Quasiconvex.lean`](Papers/arxiv_2307_04465/Quasiconvex.lean): Canonical lifts and (strictly) $\triangle$-star-quasiconvex functions (`Definition 13`, `Example 14`), monotone and continuous boundary extensions (`Remark 15`, `Lemma 16`), sublevel-set characterizations (`Theorem 17`, `Remark 18`), and Euclidean convexity of canonical lifts (`Lemma 19`).
- [`LocationProblems.lean`](Papers/arxiv_2307_04465/LocationProblems.lean): General tropically convex location problems (`Theorem 20`), regularization inside the $\max$-tropical convex hull (`Corollary 27`), and strict convexity / uniqueness criteria (`Lemma 22`).
- [`LocationExamples.lean`](Papers/arxiv_2307_04465/LocationExamples.lean): Tropical Fermat–Weber and Fréchet mean problems (`Example 23`), tropical center linear programs (`Example 24`), weighted simplex transportation problems (`Example 25`), locating tropical hyperplanes with distance attainment via tropical PCA and tropical linear regression (`Example 26`), and the concrete $3 \times 4$ matrix benchmark (`V`, including unique tropical PCA minimizer $(0,0,0)$ and linear regression ray $(\lambda,\lambda,0)$ for $\lambda \le 1$).
- [`PolyhedralReg.lean`](Papers/arxiv_2307_04465/PolyhedralReg.lean): Polyhedral convex functions, gauge-linear growth, subdifferential optimality, exact regularization thresholds, and dual gauges (`Proposition 28`, `Proposition 37`, `Remark 38`).
- [`FermatWeberReg.lean`](Papers/arxiv_2307_04465/FermatWeberReg.lean): Euclidean zero-sum hyperplane transport on the tropical projective torus, dual $L^1$ gauge integrality, counterexample on $(1/2, 1)$, and sharp exact regularization threshold $\lambda \in (0, 1/(n - 1))$ for the symmetric tropical Fermat–Weber problem (`Proposition 28` and Appendix A).
- [`TropicalProjection.lean`](Papers/arxiv_2307_04465/TropicalProjection.lean): Uniform orthant dissimilarities, tropical projection $\pi_A(x)$, explicit coordinate formula, closest-point attainment, and uniqueness for strictly increasing $\gamma$ (`Lemma 29`), bridging to `PaperLib.Geometry.Convex.TropicalConvexity.Projection`.
- [`SetSites.lean`](Papers/arxiv_2307_04465/SetSites.lean): Hull containment for location problems with closed $\max$-tropically convex sites (`Theorem 31`).
- [`ConsensusTrees.lean`](Papers/arxiv_2307_04465/ConsensusTrees.lean): Ultrametric phylogenetic tree space, tropically convex consensus methods (`Definition 32`), Pareto and co-Pareto properties on nestings (`Remark 33`, `Proposition 34`), and the tropical median supermajority/minority rule (`Proposition 35`).

### Reusable Library Modules (`PaperLib/Geometry/Convex/TropicalConvexity/`)

- `PaperLib.Geometry.Convex.TropicalConvexity.ProjectiveTorus`: The tropical projective torus $\mathbb{R}^\iota / \mathbb{R}\mathbf{1}$, canonical boundary coordinates, symmetric tropical distance $d_{\mathrm{trop}}$, asymmetric distance $d_\triangle$, tropical $L^p$ gauges, and simplex gauges.
- `PaperLib.Geometry.Convex.TropicalConvexity.ConvexHull`: $\min$- and $\max$-tropical cones, convex hulls, tropical segments, sectors, exposed points, tropical hyperplanes, box polytropes, and geodesic segments $[a, b]_\triangle$.
- `PaperLib.Geometry.Convex.TropicalConvexity.Projection`: Nearest-point tropical projection $\pi_A$ onto closed $\max$-tropically convex sets, explicit coordinate formula, closest-point attainment, uniqueness, and uniform orthant set dissimilarities $d_\gamma(A, x)$.

## Formalization Notes

All references below are to the compiled LaTeX source `main.tex` (`arXiv:2307.04465v1`, Andrei Comăneci, *Tropical convexity in location problems*).

1. **Boundary exposedness of non-closed strictly $\min$-tropically convex sets (`Proposition 6`, `main.tex` lines 465–473)**:
   - *Source statement*: Proposition 6 states that every boundary point of a strictly $\min$-tropically convex set $L \subseteq \mathbb{R}^n / \mathbb{R}\mathbf{1}$ is exposed, without requiring $v \in L$ or $L$ to be closed (the proof implicitly applies the non-exposedness dichotomy to $v \in L$).
   - *Counterexample*: On $\mathbb{R}^3 / \mathbb{R}\mathbf{1}$, the open tropical $L^2$ unit ball $L = \{x \mid \|x\|_{2,\mathrm{trop}} < 1\}$ is strictly $\min$-tropically convex, yet its boundary points lie outside $L$ and therefore cannot be exposed (`Papers.arxiv_2307_04465.exists_strictMinTropConvex_frontier_not_isExposed`).
   - *Repaired formalization*: Adding $v \in L$ (`Papers.arxiv_2307_04465.IsStrictMinTropConvex.isExposed_of_mem_frontier`) or assuming $L$ is closed (`Papers.arxiv_2307_04465.IsStrictMinTropConvex.isExposed_of_mem_frontier_of_isClosed`) yields the exact boundary exposedness conclusion.

2. **Strict sublevel converse with radial plateaus (`Theorem 17`, `main.tex` lines 752–782)**:
   - *Source statement*: The strict converse of Theorem 17 states that if $f : \mathbb{R}^n / \mathbb{R}\mathbf{1} \to \mathbb{R}$ is continuous and every nonempty sublevel set $L_{\le \alpha}(f)$ is strictly $\triangle$-star-convex with a common kernel $v$, then $f$ is strictly $\triangle$-star-quasiconvex. At line 780, the proof identifies $\operatorname{int} L_{\le f(y)}(f)$ with $L_{< f(y)}(f)$ from continuity alone, which fails when $f$ has a plateau of positive width.
   - *Counterexample*: On $\mathbb{R}^3 / \mathbb{R}\mathbf{1}$, composing the tropical $L^2$ gauge with a continuous nondecreasing radial profile equal to $1$ on $[1, 2]$ produces a continuous, nonnegative, coercive function whose nonempty sublevel sets are compact and strictly $\triangle$-star-convex at $0$, yet is not strictly $\triangle$-star-quasiconvex for any kernel (`Papers.arxiv_2307_04465.exists_continuous_strictTriangStarConvex_sublevel_not_strictQuasiconvex`).
   - *Repaired formalization*: Adding the non-plateau condition $\forall y \ne v,\ \operatorname{int}\{x \mid f(x) \le f(y)\} = \{x \mid f(x) < f(y)\}$ yields the sharp equivalence (`Papers.arxiv_2307_04465.isStrictTriangStarQuasiconvex_iff_sublevel`).

3. **Quantitative regularization threshold for the symmetric tropical Fermat–Weber problem (Appendix A, `main.tex` lines 1511–1512)**:
   - *Source statement*: For $h(x) = \sum_{i=1}^m \gamma_\infty(x - v_i)$ and $f(x) = \gamma_1(x - v)$ with $v \in \operatorname{tconv}^{\max}(v_1, \dots, v_m)$ on $\mathbb{R}^n / \mathbb{R}\mathbf{1}$, Appendix A concludes $\lambda_0 = \inf_{P \in \mathcal{P}} d_{\gamma_1^\circ}(P, 0) \ge 1$ because $\gamma_1^\circ$ takes integer values on $\mathcal{H} \cap \mathbb{Z}^n$, and hence that every minimizer of $h + \lambda f$ minimizes $h$ for all $\lambda \in (0, 1)$. While the extreme points of $\partial h(x)$ lie in $\mathcal{H} \cap \mathbb{Z}^n$, $\partial h(x)$ is their convex hull and contains non-integer subgradients with $\gamma_1^\circ(-p) < 1$ (down to $1 / (n - 1)$).
   - *Counterexample*: On $\mathbb{R}^3 / \mathbb{R}\mathbf{1}$ ($n = 3$), three distinct sites $v_1, v_2, v_3$ and $v_0 \in \operatorname{tconv}^{\max}(v_1, v_2, v_3)$ admit for every $\lambda \in (1/2, 1)$ (in particular $\lambda = 3/4$) a global minimizer of $h + \lambda f$ that is not a global minimizer of $h$ (`Papers.arxiv_2307_04465.exists_symmFW_reg_min_not_min_in_unit_interval`).
   - *Repaired formalization*: For every finite $n \ge 2$, the sharp threshold $\lambda \in (0, 1 / (n - 1))$ guarantees that every global minimizer of $h + \lambda f$ is a global minimizer of $h$ (`Papers.arxiv_2307_04465.isMinOn_symmFermatWeberObj_of_isMinOn_add_lpGauge_one`).

## Source & Attribution

- **Title**: *Tropical convexity in location problems*
- **Author(s)**: Andrei Comăneci
- **Copyright**: Copyright © 2023 Andrei Comăneci (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2307.04465 (`arXiv:2307.04465v1`); DOI: https://doi.org/10.1007/s00186-024-00869-w; Mathematical Methods of Operations Research, Volume 100 (2024), pp. 509–534
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
