# Segre's Theorem on Ovals in Desarguesian Projective Planes (`arXiv:2301.05171v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization under standard Lean axioms of Patrick J. Browne, Steven T. Dougherty, and Padraig Ó Catháin, *"Segre's theorem on ovals in Desarguesian projective planes"* (`arXiv:2301.05171v1`, *Irish Math. Soc. Bull.* 91 (2023), 37–47).

## Formalization Notes

Notes on statement and proof discrepancies identified while formalizing Patrick J. Browne, Steven T. Dougherty, and Padraig Ó Catháin, *"Segre's theorem on ovals in Desarguesian projective planes"* (`arXiv:2301.05171v1`, `Segre.tex`).

### 1. Non-Degenerate Conics vs. Smooth Conics in Proposition 6 and Corollary 11

- **Source location**: `Segre.tex`, Section 1, Definition 5 (lines 178–181), Proposition 6 (lines 186–202), and Corollary 11 (lines 258–260).
- **Note**: Definition 5 defines a conic $F(x, y, z) = 0$ to be *non-degenerate* if its projective zero locus is non-empty and does not contain an entire projective line (`IsLineFreeNonemptyConic`). The proof of Proposition 6 then states that a conic is non-degenerate if and only if its formal gradient $\nabla F(x, y, z)$ is non-zero at every point $[x : y : z]$ of the variety (`IsSmoothConic`), and deduces that every non-degenerate conic in $\mathrm{PG}_2(\mathbb{F}_q)$ contains $q + 1$ points and forms a maximal oval when $q$ is odd. Over a non-algebraically-closed field such as $\mathbb{F}_3$, a degenerate quadratic form whose restriction to a $2$-dimensional subspace is anisotropic has a unique isotropic (and singular/radical) projective point, giving a non-empty, line-free projective zero set (hence satisfying Definition 5) that has only $1$ point rather than $q + 1$ and a vanishing gradient at that point.
- **Counterexample**: In `Papers.arxiv_2301_05171.sumSqConic_zmodThree_counterexample` (`Papers/arxiv_2301_05171/Conics.lean`), over $K = \mathbb{F}_3$ ($q = 3$, odd), the conic $F(X_0, X_1, X_2) = X_0^2 + X_1^2$ satisfies `IsLineFreeNonemptyConic F`, yet its projective zero set in $\mathrm{PG}_2(\mathbb{F}_3)$ is the singleton $\{[0 : 0 : 1]\}$ of cardinality $1 \ne 3 + 1$, its formal gradient vanishes at $[0 : 0 : 1]$, it is not smooth (`¬ IsSmoothConic F`), and it is not a complete oval.
- **Amended formalization**: `Papers.arxiv_2301_05171.IsSmoothConic` requires $\nabla F(v) \ne 0$ at every nonzero $K$-rational zero $v$ of $F$. Under `IsSmoothConic F`, `IsSmoothConic.ncard_projectiveZeroSet_eq` proves $|V(F)| = q + 1$, `IsSmoothConic.isOval_projectiveZeroSet` proves $V(F)$ is an oval, and `IsSmoothConic.isMaximalOval_of_odd` proves $V(F)$ is a complete $(q + 1)$-oval in odd order (while `isOval_projectiveZeroSet_of_lineFree` preserves the second conclusion of Proposition 6 under the literal line-free hypothesis).

### 2. Slope Indices, Center of Perspectivity, and `(q + 1)`-Oval Hypothesis in Lemma 15

- **Source location**: `Segre.tex`, Section 3, Lemma 15 (lines 346–351) and Proof of Lemma 15 (lines 353–397, notably lines 374–378 and 395).
- **Note (uniqueness of tangents / `(q + 1)`-oval hypothesis)**: Lemma 15 refers to "the tangents to the oval at $p_{i+1}$ and $p_{i+2}$", and lines 360–361 of the proof assert that precisely one of the $q - 1$ non-secant lines through $p_1$ is tangent to the oval. An arbitrary oval of cardinality $< q + 1$ in $\mathrm{PG}_2(\mathbb{F}_q)$ has $q + 2 - |O| > 1$ tangent lines at each point (and arbitrary choices of tangents need not yield perspective triangles). Thus $O$ must be a $(q + 1)$-oval (`hcard : O.ncard = Nat.card K + 1`).
- **Note (slope indices and center of perspectivity)**: With $p_1 = [1 : 0 : 0]$, $p_2 = [0 : 1 : 0]$, $p_3 = [0 : 0 : 1]$ and tangent lines $L_1(k_1) : x_2 = k_1 x_3$, $L_2(k_2) : x_3 = k_2 x_1$, $L_3(k_3) : x_1 = k_3 x_2$, the pairwise tangent intersections are correctly computed as $s_1 = [k_3 : 1 : k_3 k_2]$, $s_2 = [k_1 k_3 : k_1 : 1]$, and $s_3 = [1 : k_1 k_2 : k_2]$, and Segre's identity $k_1 k_2 k_3 = -1$ holds (`segre_tangent_product_eq_neg_one`). However, the line $|p_1 s_1|$ through $[1 : 0 : 0]$ and $[k_3 : 1 : k_3 k_2]$ satisfies $x_2 = (k_2 k_3)^{-1} x_3 = -k_1 x_3$, i.e., $L_1((k_2 k_3)^{-1}) = L_1(-k_1)$ rather than $L_1(k_2 k_3)$ (and similarly $|p_2 s_2| = L_2((k_1 k_3)^{-1}) = L_2(-k_2)$ and $|p_3 s_3| = L_3((k_1 k_2)^{-1}) = L_3(-k_3)$). Consequently, the three joining lines $|p_i s_i|$ concur at the center of perspectivity $[1 : k_1 k_2 : -k_2]$ rather than $[1 : -k_3 : k_1 k_3]$ whenever $(k_2 k_3)^2 \ne 1$.
- **Counterexamples**:
  - `Papers.arxiv_2301_05171.lemma_of_tangents_small_oval_zmodFive_counterexample` (`Papers/arxiv_2301_05171/Segre.lean`): over $K = \mathbb{F}_5$, the $3$-point oval $\{[1:0:0], [0:1:0], [0:0:1]\}$ admits multiple tangent lines at $[1:0:0]$, and choosing the tangent lines $L_1(2), L_2(1), L_3(1)$ produces a triangle $(s_1, s_2, s_3)$ that is not in perspective with $(p_1, p_2, p_3)$.
  - `Papers.arxiv_2301_05171.segre_tangents_zmodFive_counterexample` (`Papers/arxiv_2301_05171/Segre.lean`): over $K = \mathbb{F}_5$, the smooth conic $4 X_0 X_1 + 3 X_1 X_2 + 2 X_2 X_0 = 0$ is a $6$-point oval through $p_1, p_2, p_3$ with tangent slopes $(k_1, k_2, k_3) = (2, 2, 1)$ ($k_1 k_2 k_3 = 4 = -1$), for which $s_1 = [1 : 1 : 2] \notin L_1(k_2 k_3) = L_1(2)$ and $[1 : -k_3 : k_1 k_3] = [1 : 4 : 2]$ is not a center of perspectivity, whereas $[1 : k_1 k_2 : -k_2] = [1 : 4 : 3]$ is.
- **Amended formalization**: Using the actual center $[1 : k_1 k_2 : -k_2]$ and explicit $(q + 1)$-oval hypothesis `hcard : O.ncard = Nat.card K + 1`, the corrected proof establishes Lemma 15 in `Papers.arxiv_2301_05171.lemma_of_tangents` and `Papers.arxiv_2301_05171.lemma_of_tangents_exists`.

### 3. Gradient, Tangent Direction, and Secant Line Typos in Examples 4 and 8

- **Source location**: `Segre.tex`, Section 1, Example 4 (lines 169–171) and the prose following Example 8 (line 230).
- **Note**: For $F(x, y, z) = x^2 - yz$, the formal gradient is $\nabla F = [2x : -z : -y]$ (printed as $[2x : -y : -z]$, which coincides at $p = [1 : 1 : 1]$ where $\nabla F(1, 1, 1) = [2 : -1 : -1]$), and the tangent parameterization at $p = [1 : 1 : 1]$ is $[1 : 1 + t : 1 - t] = p + t[0 : 1 : -1]$ (printed as $p + t[0 : 1 : 1]$ immediately before $[1 : 1 + t : 1 - t]$). Similarly, in the prose following Example 8 (line 230), the secant line through $q = [0 : 0 : 1]$ parametrized by $[t : \alpha t : 1]$ satisfies $y = \alpha x$ (printed as $x = \alpha y$).
- **Amended formalization**: `Papers.arxiv_2301_05171.formalGrad_parabolaConic`, `Papers.arxiv_2301_05171.parabolaConic_tangent_at_ones`, and `Papers.arxiv_2301_05171.parabolaConic_secant_at_e2` (`Papers/arxiv_2301_05171/Conics.lean`) formalize the exact gradient $[2x : -z : -y]$, tangent parameterization $[1 : 1 + t : 1 - t]$, and secant line $y = \alpha x$ (`![-α, 1, 0]`).

### 4. Characteristic-Not-Two Hypothesis in Example 14

- **Source location**: `Segre.tex`, Section 2, Example 14 (lines 319–332).
- **Note**: Example 14 takes $P_1 = [-1 : 1 : 1]$, $P_2 = [1 : -1 : 1]$, and $P_3 = [1 : 1 : -1]$ as a second triangle in perspective with the coordinate triangle $([1:0:0], [0:1:0], [0:0:1])$ through $[1:1:1]$. When $\mathrm{char}(K) = 2$ (i.e., $(2 : K) = 0$), $-1 = 1$ in $K$, so $P_1 = P_2 = P_3 = [1 : 1 : 1]$ and the triple fails to form a triangle.
- **Sharpness and formalization**: `Papers.arxiv_2301_05171.isTriangle_desarguesExampleQ_iff_two_ne_zero` (`Papers/arxiv_2301_05171/Desargues.lean`) proves that $(P_1, P_2, P_3)$ forms a triangle if and only if `(2 : K) ≠ 0`, and `Papers.arxiv_2301_05171.desarguesExample_complete` proves all incidences, distinct sides, unique intersections, rank-deficiency, and axis collinearity under `(2 : K) ≠ 0` (specialized to $\mathrm{PG}_2(\mathbb{F}_3)$ in `desarguesExample_zmodThree`).

## Source & Attribution

- **Title**: *Segre's theorem on ovals in Desarguesian projective planes*
- **Author(s)**: Patrick J. Browne, Steven T. Dougherty, Padraig Ó Catháin
- **Copyright**: Copyright © 2023 Patrick J. Browne, Steven T. Dougherty, Padraig Ó Catháin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2301.05171 (`arXiv:2301.05171v1`); DOI: https://doi.org/10.33232/bims.0091.37.47; *Irish Math. Soc. Bull.* 91 (2023), 37–47.
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all definitions, propositions, lemmas, theorems, corollaries, examples, and remarks in `arXiv:2301.05171v1` (`Segre.tex`) unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Axiomatic projective planes, smooth conics, and the Bose–Qvist bound**:
   - Equivalence of the four-point non-collinearity axiom with the `Configuration.ProjectivePlane` axioms (`exists_four_points_no_three_collinear`, `projectivePlaneOfFourPoints`) and verification on the standard frame `{[1:0:0], [0:1:0], [0:0:1], [1:1:1]}` in `PG₂(K) = (ℙ K (Fin 3 → K), ℙ K (Fin 3 → K))`.
   - Formal gradients (`formalGrad`), Euler's homogeneity identity (`dotProduct_formalGrad_eq`), smooth conics (`IsSmoothConic`), uniqueness of the tangent line `[formalGrad F v]` at every point `[v]` of a smooth conic (`isTangentLine_formalGrad_of_isSmoothConic`, `eq_formalGrad_of_isTangentLine_of_isSmoothConic`, `existsUnique_tangentLine_of_isSmoothConic`), the `(q + 1)` point count and maximal-oval property over finite fields of odd order (`IsSmoothConic.ncard_projectiveZeroSet_eq`, `IsSmoothConic.isMaximalOval_of_odd`), and the parabola conic `X₀² - X₁ X₂` examples (`parabolaConic_tangent_at_ones`, `parabolaConic_secant_ones_e2`, `parabolaConic_tangent_at_e2`, `parabolaConic_secant_at_e2`, `parabolaConic_projectiveZeroSet_eq_param`).
   - General Bose–Qvist oval cardinality bounds (`≤ q + 2` for even `q`, `≤ q + 1` for odd `q`) and unique tangent lines on `(q + 1)`-ovals in `PaperLib.Combinatorics.Configuration.Oval`.
2. **The Desargues configuration**:
   - Coordinate-free Desargues' theorem (`Configuration.ofField.desargues`, `desargues_exists`, `desargues_mkPoint`) in `PaperLib.Combinatorics.Configuration.Desargues`.
   - Tan's coordinate determinant proof in the standard projective frame (`desargues_side_det`, `desargues_axis_matrix_mulVec_ones`, `desargues_theorem_standard_frame`) and full verification of Example 14 (`desarguesExample_complete`, `isTriangle_desarguesExampleQ_iff_two_ne_zero`, `desarguesExample_zmodThree`).
3. **The Lemma of the Tangents and Segre's theorem**:
   - Standard-frame tangent pencils (`tangentPencil₁`, `tangentPencil₂`, `tangentPencil₃`), Segre's tangent-product identity `k₁ k₂ k₃ = -1` (`segre_tangent_product_eq_neg_one`), and the Lemma of the Tangents (`lemma_of_tangents`, `lemma_of_tangents_exists`, with counterexamples `segre_tangents_zmodFive_counterexample` and `lemma_of_tangents_small_oval_zmodFive_counterexample`).
   - Segre's theorem (`segre_theorem_normalized`, `segre_theorem_projectively_equivalent`, `segre_theorem`, `segre_theorem_of_ringChar_ne_two`, `segre_theorem_degree_two_eq`) proving that every `(q + 1)`-oval in `PG₂(𝔽_q)` of odd order is the zero locus of a smooth conic projectively equivalent to `X₀ X₁ + X₁ X₂ + X₂ X₀`, together with projective equivalence of all smooth conics over any finite field (`segre_theorem_conics_equiv_segreConic`, `all_smooth_conics_projectively_equivalent`, and `all_smooth_conics_zmodTwo_witness`).

## Module Map

| Source Section | Module | Key Declarations |
|:--- |:--- |:--- |
| Introduction & Section 1 (`Segre.tex`, lines 89–260) | [`Papers/arxiv_2301_05171/Conics.lean`](Papers/arxiv_2301_05171/Conics.lean) | `exists_four_points_no_three_collinear`, `projectivePlaneOfFourPoints`, `formalGrad`, `IsSmoothConic`, `isTangentLine_formalGrad_of_isSmoothConic`, `IsSmoothConic.ncard_projectiveZeroSet_eq`, `IsSmoothConic.isMaximalOval_of_odd`, `sumSqConic_zmodThree_counterexample`, `segreConic`, `parabolaConic` |
| Section 2 (`Segre.tex`, lines 267–333) | [`Papers/arxiv_2301_05171/Desargues.lean`](Papers/arxiv_2301_05171/Desargues.lean) | `desargues_side_det`, `desargues_axis_matrix_mulVec_ones`, `desargues_theorem_standard_frame`, `desarguesExample_complete`, `isTriangle_desarguesExampleQ_iff_two_ne_zero`, `desarguesExample_zmodThree` |
| Section 3 (`Segre.tex`, lines 335–457) | [`Papers/arxiv_2301_05171/Segre.lean`](Papers/arxiv_2301_05171/Segre.lean) | `tangentPencil₁`, `tangentPencil₂`, `tangentPencil₃`, `segre_tangent_product_eq_neg_one`, `lemma_of_tangents`, `lemma_of_tangents_exists`, `segre_tangents_zmodFive_counterexample`, `lemma_of_tangents_small_oval_zmodFive_counterexample`, `segre_theorem`, `segre_theorem_projectively_equivalent`, `segre_theorem_conics_equiv_segreConic`, `all_smooth_conics_projectively_equivalent`, `all_smooth_conics_zmodTwo_witness` |
| Reusable Incidence Geometry | `PaperLib.Combinatorics.Configuration.Desargues`, `PaperLib.Combinatorics.Configuration.Oval` | `Configuration.CollinearTriple`, `Configuration.IsTriangle`, `Configuration.InPerspective`, `Configuration.ofField.desargues`, `Configuration.IsOval`, `Configuration.ProjectivePlane.ncard_le_of_isOval`, `Configuration.ProjectivePlane.existsUnique_tangentLine_of_isOval_ncard_eq_add_one` |
