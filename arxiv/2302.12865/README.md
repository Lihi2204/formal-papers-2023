# Formalization of `arXiv:2302.12865`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

A Lean 4 formalization of Vikhrov A. Anton's preprint *Density of generic metric spaces in the Gromov--Hausdorff class* (`arXiv:2302.12865v1`, 2023-02-24), proving that generic metric spaces (spaces with strictly positive separation radius, triangle defect, and automorphism distortion) are everywhere dense in the Gromov--Hausdorff class $\mathcal{GH}$.

## Formalization Notes

The notes below record two boundary-condition omissions in Vikhrov A. Anton's preprint *Density of generic metric spaces in the Gromov--Hausdorff class* (`arXiv:2302.12865v1`, 2023-02-24; `comm_metr_space_dense_eng.tex`), together with the amended statements and Lean-verified counterexamples in [`Errata.lean`](Papers/arxiv_2302_12865/Errata.lean).

### 1. Non-constancy in Proposition 13

- **Source location**: `comm_metr_space_dense_eng.tex`, Subsection 2.3, lines 282–288 (Proposition 13).
- **Source statement**: A non-decreasing function $f : \mathbb{R}_{\ge 0} \to \mathbb{R}_{\ge 0}$ with $f(0) = 0$ is metrically convex if and only if $f(b + c) \le f(b) + f(c)$ for all $b, c > 0$.
- **Note**: Earlier in the same subsection (lines 258–260), a metrically convex function is explicitly defined to be *non-constant*. The constant zero function $f_0 \equiv 0$ is non-decreasing, satisfies $f_0(0) = 0$, and satisfies $f_0(b + c) \le f_0(b) + f_0(c)$ for all $b, c > 0$, yet $f_0$ is constant (so not metrically convex) and $f_0 \circ d_X$ fails to separate distinct points on any nontrivial metric space.
- **Formalized counterexample**: `Papers.arxiv_2302_12865.erratum_metricallyConvex_const_zero` in [`Errata.lean`](Papers/arxiv_2302_12865/Errata.lean) verifies all three hypotheses for $f_0 \equiv 0$ while proving `¬ Metric.IsMetricallyConvex f₀` and failure of point separation on `Simplex 2`.
- **Amended formalization**: `Metric.isMetricallyConvex_iff_add_le_of_monotone` in `PaperLib/Topology/MetricSpace/Generic.lean` includes the non-constancy hypothesis `¬ ∃ c : ℝ≥0, f = Function.const ℝ≥0 c`.

### 2. Strict positivity of $\delta$ and $c$ in Theorem 19

- **Source location**: `comm_metr_space_dense_eng.tex`, Section 3, lines 347–349 (Theorem 19).
- **Source statement**: For any non-negative $\delta, c \ge 0$ and any $X \in \mathcal{GH}$, in a $(\delta + c)$-neighborhood of $X$ there exists a generic metric space $U$ such that $\mathrm{s}(U) \ge \delta/3 + 2c$, $\mathrm{t}(U) \ge 2c$, and $\mathrm{e}(U) \ge \delta/3$.
- **Note**: The conclusion fails when $\delta = 0$ (both for $c = 0$ and for $c > 0$), and the proof in lines 358–470 invokes $\varepsilon = 4\delta/3 > 0$ (for the $\varepsilon$-ladder $l_\varepsilon$) and Proposition 17 with $2c > 0$ (for the metric shift $Z + 2c$):
  1. **Case $\delta = 0, c = 0$**: The $(\delta + c)$-neighborhood condition forces $\mathrm{d}_{\mathrm{GH}}(X, U) = 0$. For $X = [0, 1]$, any generic space $U$ has positive separation radius $\mathrm{s}(U) > 0$, so $U$ cannot approximate points in $[0, 1]$ at distance less than $\mathrm{s}(U)/2$. For $X = \triangle_2$ (the two-point simplex), $\mathrm{d}_{\mathrm{GH}}(\triangle_2, U) = 0$ and $\mathrm{s}(U) > 0$ imply $\#U \le 2$, whence $\mathrm{t}(U) = \infty$ and swapping the two points gives $\mathrm{e}(U) = 0$.
  2. **Case $\delta = 0, c > 0$**: Taking $X = \triangle_2$ and $c = 1/8$, any nonempty metric space $U$ satisfying $\mathrm{d}_{\mathrm{GH}}(\triangle_2, U) \le 1/8$ and $\mathrm{t}(U) \ge 2c = 1/4$ partitions into two clusters of diameter at most $1/4$ separated by at least $3/4$. If either cluster contains two distinct points $x \neq y$, then $d_U(x, y) \le 1/4 \le \mathrm{t}(U)$, so the transposition swapping $x$ and $y$ is a non-identity isometry of $U$ and $\mathrm{e}(U) = 0$; if both clusters are singletons, then $\#U \le 2$ and again $\mathrm{e}(U) = 0$.
  3. **Case $\delta > 0, c = 0$ in the proof's constructions**: Both proof constructions in lines 351–470 rely essentially on the additive shift $U \mapsto U + 2c$ with $c > 0$ to achieve $\mathrm{t}(U) > 0$: without shifting ($c = 0$), the one-point three-point space has distances $\delta/3, 2\delta/3, \delta$ (`t = 0`), and for any nontrivial $X$ and $\varepsilon > 0$ the unshifted subdivision $Z(X, \varepsilon)$ contains collinear triples $(z_1, z_3, z_2)$ with $d(z_1, z_3) + d(z_3, z_2) = (d(z_1, z_2) - \varepsilon/4) + \varepsilon/4 = d(z_1, z_2)$ (`t = 0`).
- **Formalized counterexamples**:
  - `Papers.arxiv_2302_12865.erratum_base_theorem_delta_zero_c_zero_Icc` and `Papers.arxiv_2302_12865.erratum_base_theorem_delta_zero_c_zero_simplexTwo` in [`Errata.lean`](Papers/arxiv_2302_12865/Errata.lean) refute the case $\delta = 0, c = 0$ on `Set.Icc (0 : ℝ) 1` and `Simplex 2`.
  - `Papers.arxiv_2302_12865.erratum_base_theorem_delta_zero_c_pos_simplexTwo` and `Papers.arxiv_2302_12865.not_exists_generic_near_simplexTwo_delta_zero` in [`Errata.lean`](Papers/arxiv_2302_12865/Errata.lean) refute the case $\delta = 0, c = 1/8$ on `Simplex 2`.
  - `Papers.arxiv_2302_12865.erratum_threePointGeneric_c_zero` and `Papers.arxiv_2302_12865.erratum_rigidSubdiv_c_zero` in [`Errata.lean`](Papers/arxiv_2302_12865/Errata.lean) prove that both unshifted constructions at $c = 0, \delta > 0$ have $\mathrm{t}(U) = 0$ and are not generic.
- **Amended formalization**: `Papers.arxiv_2302_12865.exists_generic_near` and `Papers.arxiv_2302_12865.exists_generic_near_ghClass` in [`MainTheorems.lean`](Papers/arxiv_2302_12865/MainTheorems.lean) assume strict positivity `0 < δ` and `0 < c`, which is sufficient for the main density theorem `Papers.arxiv_2302_12865.dense_isGenericGHClass`.

## Source & Attribution

- **Title**: *Density of generic metric spaces in the Gromov--Hausdorff class*
- **Author(s)**: Vikhrov A. Anton
- **Copyright**: Copyright © 2023 Vikhrov A. Anton (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2302.12865 (`arXiv:2302.12865v1`, 2023-02-24); arXiv math.MG (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

- **Axiomatic basis**: All definitions and theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero additional axioms.
- **Universe-level treatment of $\mathcal{GH}$**: The source preprint works in von Neumann--Bernays--Gödel set theory to form the proper class $\mathcal{GH}$ of all metric spaces up to isometry. In Lean's type theory, for any universe level `u`, `GHClass.{u}` (`Type (u + 1)`) models the quotient of `Metric.NonemptyMetricSpace.{u}` by isometric equivalence, endowed with the extended Gromov--Hausdorff pseudometric `ghClassEDist`.
- **Source discrepancies**: Two boundary-hypothesis omissions in the source preprint are amended in the main theorems and accompanied by Lean-verified counterexamples; see `## Formalization Notes`.

## Source-to-Module Map

| Source section (`comm_metr_space_dense_eng.tex`) | Lean module | Summary |
|:--- |:--- |:--- |
| Section 2 & Subsection 2.3 (lines 126–194, 257–302) | [`Preliminaries.lean`](Papers/arxiv_2302_12865/Preliminaries.lean) | Hausdorff neighborhood formulas, functional correspondences, $2\,\mathrm{d}_{\mathrm{GH}}(A,B) = \inf_R \mathrm{dis}(R)$, $\mathcal{GH}$ pseudometric quotient, simplices $\triangle_n$, $2\,\mathrm{d}_{\mathrm{GH}}(\triangle_1, X) = \mathrm{diam}(X)$, and metrically convex distortion bounds |
| Subsections 2.1 & 2.2 (lines 195–256) | [`Subdivision.lean`](Papers/arxiv_2302_12865/Subdivision.lean) | Generalized walks $\mathbb{L}(x, y)$, canonical projection $\pi(G)$, uniform lower-bound metric criterion, polygon inequality equivalence (Lemma 6), general metric subdivisions (Construction 7), and shortest-walk distance formulas (Lemma 8) |
| Section 3, Part I (lines 303–470) | [`Rigidity.lean`](Papers/arxiv_2302_12865/Rigidity.lean) | $\varepsilon$-ladder $l_\varepsilon$, order-automorphism rigidity on well-orders (Lemma 18), $\#I = 1$ subdivision $Z(X, \varepsilon)$, 7-class distance classification, $\varepsilon/4$-neighbor cardinality invariance, and $\mathrm{s}(Z) \ge \varepsilon/4$, $\mathrm{e}(Z) \ge \varepsilon/4$, $\mathrm{ed}_{\mathrm{GH}}(X, Z) \le 3\varepsilon/4$ |
| Section 3, Part II (lines 347–357, 468–472) | [`MainTheorems.lean`](Papers/arxiv_2302_12865/MainTheorems.lean) | Three-point generic space for $X = \triangle_1$, shifted subdivision $Z(X, 4\delta/3) + 2c$, quantitative approximation theorem (`exists_generic_near`, Theorem 19 for $\delta, c > 0$), and density `dense_isGenericGHClass` |
| Discrepancies in Subsection 2.3 & Section 3 | [`Errata.lean`](Papers/arxiv_2302_12865/Errata.lean) | Counterexamples on `Simplex 2`, `Set.Icc (0 : ℝ) 1`, `ThreePointGeneric δ 0`, and `RigidSubdiv X ε` for the boundary cases of Proposition 13 and Theorem 19 |

## Reusable Library Extensions

General metric-geometry definitions and theorems used across this formalization live in `PaperLib/Topology/MetricSpace/Generic.lean`:
- Rigidity invariants `Metric.sepRadius`, `Metric.triangleDefect`, `Metric.autDistortion`, the predicate `Metric.IsGeneric`, isometric-equivalence invariance (`IsometryEquiv.isGeneric_iff`), and positive/negative witnesses (`Metric.ScaleneTriple`, `Metric.TwoPointDiscrete`, `Set.Icc (0 : ℝ) 1`).
- Metrically convex functions `Metric.IsMetricallyConvex` (including `Metric.isMetricallyConvex_iff_add_le_of_monotone`), induced metric spaces `Metric.MetricallyConvexSpace`, the Gromov--Hausdorff distortion bound `Metric.correspondenceEGHDist_metricallyConvexSpace_le`, additive shifts `Metric.MetricShift` ($X + c$), and $\varepsilon$-ladder functions `Metric.ladder`.

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module Papers.arxiv_2302_12865
```
