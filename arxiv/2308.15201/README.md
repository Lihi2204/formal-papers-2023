# Formalization of `arXiv:2308.15201v1`: Hermitian Interpolation with Locally Generated $C^1$-Splines

## Formalization Notes

The notes below record mathematical statement and formula discrepancies found while formalizing L. L. Stachó, *"On Hermitian interpolation of first order data with locally generated C1-splines over triangular meshes"* (`arXiv:2308.15201v1`, compiled source `main.tex` lines `1–2538`, excluding `\DEL{...}` draft blocks and post-`\end{document}` text). Each item below is backed by a compiling counterexample on genuine Euclidean and triangle carriers in [`Errata.lean`](Papers/arxiv_2308_15201/Errata.lean) under standard Lean axioms.

---

### 1. Fixed Vertex Index and Quartic Exponent in `(1.1)` (`main.tex`, Section 1, lines 223–229)

- **Source statement (`arXiv:2308.15201v1`, Section 1, `(1.1)`, lines 225–226)**:
  - Line 225 prints $F_0(\mathbf{x}) = \sum_{i=1}^3 [\Phi(\lambda_i(\mathbf{x})) f_i + \Theta(\lambda_i(\mathbf{x})) A_i(\mathbf{x} - \mathbf{p}_1)]$ with fixed $\mathbf{p}_1$ rather than $\mathbf{p}_i$.
  - Line 226 prints $H(\mathbf{x}) = 30 \lambda_1(\mathbf{x})^2 \lambda_2(\mathbf{x})^2 \lambda_3^2(\mathbf{x})^2 \sum_{k=1}^3 \lambda_k(\mathbf{x})^{-1} (M_k \mathbf{u}_k / G_k \mathbf{u}_k)$, making the $\lambda_3$ factor quartic ($\lambda_3^4$) instead of quadratic ($\lambda_3^2$).
- **Discrepancy and counterexample**:
  - With fixed $\mathbf{p}_0$ (0-indexed for $\mathbf{p}_1$), `eq11LiteralF0` fails to interpolate $g.\mathrm{val}(1) = 1$ at vertex $\mathbf{p}_1$ on `stdPlanarTriangle` (`eq11LiteralF0_not_vertex_interp` in `Errata.lean`).
  - With $\lambda_3^4$, `eq11LiteralQuarticH` vanishes to order $\ge 3$ along the opposite edge $[\mathbf{p}_0, \mathbf{p}_1]$ and violates the RSD modifier condition (`IsRsdMod`) at the midpoint (`eq11LiteralQuarticH_not_isRsdMod` in `Errata.lean`).
- **Repair formalized**: `basicTriInterp` (`Preliminaries.lean`) uses $\mathbf{x} - \mathbf{p}_i$, matching `(1.3)` and `(2.2)`, and Example 3.15(a) (`rsdCorrection_ex315a_eq_poly` in `RsdAlgorithm.lean`) uses the symmetric quadratic product $30 \lambda_0^2 \lambda_1^2 \lambda_2^2$.

---

### 2. Closed-Domain $C^1$ Extension Remark (`main.tex`, Section 2, lines 423–427)

- **Source statement (`arXiv:2308.15201v1`, Section 2, lines 416–427)**:
  - Defines $\mathcal{C}^1(\Omega)$ for sets with dense interior as continuous functions $f \in \mathcal{C}(\Omega)$ whose partial derivatives on $\Omega^\circ$ extend continuously to $\Omega$, and states as a consequence of Whitney's extension theorem that when $\Omega$ is closed in $\mathbb{R}^N$, every $f \in \mathcal{C}^1(\Omega)$ restricts from a function in $C^1(\mathbb{R}^N)$.
- **Discrepancy and counterexample**:
  - Whitney's extension theorem requires compatibility of Taylor remainders along $\Omega$ (guaranteed on convex or Whitney-quasi-convex domains, not arbitrary closed sets with dense interior).
  - On the closed planar cusp-slit domain `cuspSlitDomain` $= \{x \in \mathbb{R}^2 \mid x_0 \le 0 \text{ or } x_0^3 \le |x_1|\}$ (whose interior is dense: `cuspSlitDomain_subset_closure_interior`), the piecewise function `cuspSlitFun` ($0$ for $x_0 \le 0$, $\operatorname{sgn}(x_1) x_0^2$ for $x_0 > 0$) belongs to $\mathcal{C}^1(\Omega)$ (`isC1On_cuspSlitFun`) yet admits no $C^1(\mathbb{R}^2)$ extension (`not_exists_contDiff_extension_cuspSlitFun` in `Errata.lean`).
- **Repair formalized**: `CalculusDomains.lean` and `CalculusChainRules.lean` prove convex within-domain differentiability (`hasFDerivWithinAt_c1FDeriv_of_convex`) and chain rules directly for convex domains with dense interior (`[0, 1]`, $\mathbb{R}_+^N$, $\Delta_3$, triangles) without assuming global $C^1(\mathbb{R}^N)$ extendability on arbitrary closed sets.

---

### 3. Omitted Normal-Derivative Boundary Conditions in Proposition 3.14 (`main.tex`, Section 3, lines 1218–1227)

- **Source statement (`arXiv:2308.15201v1`, Section 3, Proposition 3.14, lines 1218–1227)**:
  - Asserts that if $[\Psi_0, \Psi_1]$ is an admissible shape pair and $h_0, h_1 \in \mathcal{C}_0^1(\mathbb{R}_+^2)$ satisfy $h_0(t, 1-t) = \Psi_0'(t)$ and $h_1(t, 1-t) = \Psi_1'(t)(1-t)$ for $t \in [0, 1]$ (the text also omits subscript `_r` on $h$ in lines 1221–1222), then $[\Psi_0, \Psi_1, \chi_0, \chi_1]$ with $\chi_r(t_1, t_2, t_3) = h_r(t_1, t_2) t_3$ is an RSD tuple.
- **Discrepancy and counterexample**:
  - For $\chi_r(t_1, t_2, t_3) = h_r(t_1, t_2) t_3$ to satisfy Theorem 3.5's condition $D_m \chi_r = 0$ on the faces $t_1 = 0$ and $t_2 = 0$, $h_r$ must additionally satisfy vanishing normal derivatives $D_1 h_r(0, t_2) = 0$ and $D_2 h_r(t_1, 0) = 0$ (0-indexed partial derivatives `0` and `1` in Lean).
  - Taking `prop314CounterH0` $(t_0, t_1) = 30 t_0^2 t_1^2 + t_0 t_1 (1 - t_0 - t_1)$ and `prop314CounterH1` $(t_0, t_1) = 12 t_0^2 t_1^2$, both belong to $\mathcal{C}_0^1(\mathbb{R}_+^2)$ and match $\Phi'(t)$ and $\Theta'(t)(1 - t)$ on $t_0 + t_1 = 1$, yet fail to form an RSD rule or generate an RSD modifier (`prop314_counterexample` in `Errata.lean`).
- **Repair formalized**: `isRsdRuleOn_of_prod_t2` (`RsdAlgorithm.lean`) adds the explicit vanishing normal-derivative hypotheses along the boundary rays $\{(0, t)\}$ and $\{(t, 0)\}$.

---

### 4. Insufficient Shape Regularity and Omitted $\Psi_1'(1) = 0$ in Remark 3.16 (`main.tex`, Section 3, lines 1266–1276)

- **Source statement (`arXiv:2308.15201v1`, Section 3, Remark 3.16, lines 1266–1276)**:
  - States that for any $\psi \in \mathcal{C}([0,1])$ with $\psi(0) = \psi'(0) = \psi'(1) = 0$, there exists $h \in \mathcal{C}_0^1(\mathbb{R}_+^2)$ with $\psi'(t) = h(t, 1-t)$ (printed `0-t` on line 1271), and concludes that every admissible pair $[\Psi_0, \Psi_1]$ with $\Psi_0'(1) = 0$ yields a product RSD tuple $[ \Psi_0, \Psi_1, h_0(t_1, t_2) t_3, h_1(t_1, t_2) t_3 ]$ (printing $h_0$ twice on line 1275).
- **Discrepancy and counterexamples**:
  - Even for $\psi \in C^1([0,1])$, $\psi'(t)$ need not belong to $C^1([0,1])$, precluding any $C^1(\mathbb{R}_+^2)$ extension $h(t, 1-t) = \psi'(t)$: the piecewise quadratic $C^1 \setminus C^2$ function `tentShape` makes `(tentShape, ThetaShape)` admissible (`isAdmissibleShapePair_tentShape_ThetaShape`) yet admits no $C^1(\mathbb{R}_+^2)$ edge extension of `tentShape'` (`not_exists_isC1On_edge_ext_tentShape`) and no product RSD rule (`not_exists_prod_isRsdRule_tentShape`).
  - Moreover, $D_1 h_1(0, t_2) = 0$ and $D_2 h_1(t_1, 0) = 0$ force $\frac{d}{dt}[\Psi_1'(t)(1-t)] = 0$ at $t = 0, 1$, hence $\Psi_1'(1) = 0$ (and $\Psi_0''(0) = \Psi_0''(1) = 0$). For `cubicRightShape` $\Psi_1(t) = t^3$ ($\Psi_1'(1) = 3 \ne 0$), `(PhiShape, cubicRightShape)` is admissible (`isAdmissibleShapePair_PhiShape_cubicRightShape`), yet admits no product RSD rule (`not_exists_prod_isRsdRule_cubicRightShape`).
- **Repair formalized**: `exists_isC0OneOn_edge_ext` and `exists_isRsdRuleOn_of_vanishing_second_derivs` (`RsdAlgorithm.lean`) assume $C^2$ regularity on $[0, 1]$ together with $\Psi_0'(0) = \Psi_0'(1) = \Psi_0''(0) = \Psi_0''(1) = 0$ and $\Psi_1'(0) = \Psi_1'(1) = \Psi_1''(0) = 0$.

---

### 5. Missing $1/2$ Factor in `(4.14)` (`main.tex`, Section 4, Corollary 4.12, lines 1711–1714)

- **Source statement (`arXiv:2308.15201v1`, Section 4, Corollary 4.12, `(4.14)`, lines 1711–1713)**:
  - Prints $\mathfrak{F}_{\mathbf{P},\mathbf{U}}^{\bm{\Pi}^{[s]}} \mathbf{1} = \sum_{(\ell, m, n) \in S_3} \{ \frac{1}{2} \Psi_0(\lambda_\ell) + \chi^{[s]}(\lambda_\ell, \lambda_m, \lambda_n) \}$ (also omitting the subscript $0$ on $\chi_0^{[s]}$, and printing $\Psi_0$ for $\Psi_0'$ in line 1724 of the proof).
- **Discrepancy and counterexample**:
  - Since $\chi_0^{[s]}(t_\ell, t_m, t_n)$ is symmetric in $(t_\ell, t_m)$, each term appears twice when summing over all six permutations in $S_3$, so the coefficient of $\chi_0^{[s]}$ in the sum over $S_3$ is $\frac{1}{2}$, matching the $\frac{1}{2}$ in front of $\Psi_0$ and Proposition 4.4's three-term sum over $S_3^+$.
  - On `stdPlanarTriangle` with the degree-5 rule of Example 3.15(a) (which satisfies `HasRangeShift`), evaluating the literal sum without the factor $1/2$ at the centroid $(1/3, 1/3)$ gives `37 / 27` instead of `1` (`cor412_literal_eq414_counterexample` in `Errata.lean`).
- **Repair formalized**: `rsdInterp_chiSymm_constGerm_one` (`RangeShiftExistence.lean`) proves the formula with `(1 / 2) * chiSymm χ₀ (permBaryTriple T l m n x)`.

---

### 6. Scaling Factor and Singularity at the Origin in Theorem 4.15's Proof `(4.16)` (`main.tex`, lines 1843–1937)

- **Source statement (`arXiv:2308.15201v1`, Section 4, proof of Theorem 4.15, lines 1843–1898)**:
  - Theorem 4.15 asserts the existence of $\chi_0^*, \chi_1^* \in \mathcal{C}_0^1(\mathbb{R}_+^3)$ extending any admissible pair $(\Psi_0, \Psi_1)$ with $d$-symmetric $\Psi_0$ to a range-shift RSD tuple (the statement on line 1807 writes $\mathcal{C}_0(\mathbb{R}_+^3)$, intending $\mathcal{C}_0^1(\mathbb{R}_+^3)$). Its proof defines $\delta(\mathbf{t})$ via `(4.14)` without the $1/2$ factor on $\chi_0^{[s]}$ (line 1848) and defines $\chi_0^* = \chi_0^{[s]} + \frac{1}{6}\widehat{\delta}$ on $\Omega = \mathbb{R}_+^3 \setminus \{0\}$ with $\widehat{\delta}(\mathbf{t}) = \delta(\mathbf{t} / s(\mathbf{t}))$ (`s(t) = t₁ + t₂ + t₃`, `(4.16)`, lines 1891–1898).
- **Discrepancy and counterexample**:
  - Even on $\mathbb{R}_+^3 \setminus \{0\}$, substituting $\widehat{\delta}$ into the $S_3$-sum multiplies $\delta$ by $3$ (not $6$), because only the $S_3^+$ sum has $3$ distinct terms while the full $S_3$ sum duplicates pairs; thus $\frac{1}{6}$ must be $\frac{1}{3}$ (or equivalently $1$ when $\delta$ is written as the discrepancy without the $1/6$ prefactor inside the sum).
  - Furthermore, the homogeneous degree-0 radial extension $\widehat{\delta}(\mathbf{t}) = \delta(\mathbf{t} / s(\mathbf{t}))$ fails to have a limit at $0 \in \mathbb{R}_+^3$ whenever $\delta \not\equiv 0$ on $\Delta_3$. Adding the $C_0^1(\mathbb{R}_+^3)$ interior bubble $27 t_0^2 t_1^2 t_2^2$ to `chiEx315a₀` produces a valid symmetric RSD rule `χ₀Perturb` on $\mathbb{R}_+^3$ for which both literal $\frac{1}{6}\widehat{\delta}$ variants violate `HasRangeShift` and the un-damped radial extension fails `ContinuousOn (nonnegOrthant 3)` (`thm415_literal_proof_formula_counterexample` in `Errata.lean`).
- **Repair formalized**: `exists_hasRangeShift_isRsdRuleOn_nonnegOrthant` (`RangeShiftExistence.lean`) repairs the construction on all of $\mathbb{R}_+^3$ (including $0$) using radial quadratic damping $\chi_0^*(\mathbf{t}) = \chi_0^{[s]}(\mathbf{t}) + \frac{1}{3} s(\mathbf{t})^2 \delta(\mathbf{t} / s(\mathbf{t}))$ (with $0$ at $\mathbf{t} = 0$), which satisfies $C_0^1(\mathbb{R}_+^3)$, preserves boundary values and boundary derivatives, and satisfies `HasRangeShift` since $s(\mathbf{t}) = 1$ on $\Delta_3$.

---

### 7. Duplicated Cyclic Permutation Term in Corollary 5.13, `(5.14)` (`main.tex`, Section 5, lines 2443–2450)

- **Source statement (`arXiv:2308.15201v1`, Section 5, Corollary 5.13, `(5.14)`, line 2448)**:
  - Prints the right-hand side of the second condition in `(5.14)` as
    $t_1 [\chi_0(t_1, t_2, t_3) + \chi_0(t_2, t_3, t_1) + \chi_0(t_2, t_3, t_1)]$,
    repeating $\chi_0(t_2, t_3, t_1)$ instead of $\chi_0(t_3, t_1, t_2)$.
- **Discrepancy and counterexamples**:
  - On the degree-6 affine-invariant rule of Example 5.15 (`chiEx315a₀`, `phiEx515`), the literal duplicated-term identity fails at $t = (1/2, 1/6, 1/3) \in \Delta_3$ (`cor513_literal_eq514_ex515_false` in `Errata.lean`).
  - More generally, no range-shift RSD rule $[\Psi_0, \Psi_1, \chi_0, \chi_1]$ and continuous function $\varphi$ on $\Delta_3$ can satisfy the duplicated-term identity identically on $\Delta_3$ (`cor513_literal_eq514_inconsistent` in `Errata.lean`).
- **Repair formalized**: `isAffineInvariant_of_hasRangeShift_mul` (`AffinityCharacterization.lean`) uses the third cyclic permutation $\chi_0(t_3, t_1, t_2)$ required by Proposition 5.9 (`(5.10)`).

## Source & Attribution

- **Title**: *On Hermitian interpolation of first order data with locally generated C1-splines over triangular meshes*
- **Author(s)**: L. L. Stachó
- **Copyright**: Copyright © 2023 L. L. Stachó (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2308.15201 (`arXiv:2308.15201v1`, specifically `arXiv:2308.15201v1`); arXiv math.NA (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This folder formalizes **100% of the compiled mathematical content** (Sections 1–5) of L. L. Stachó's preprint `main.tex` (`arXiv:2308.15201v1`, lines `1–2538`, excluding commented/deleted `\DEL{...}` draft material and post-`\end{document}` text), strictly inside `namespace Papers.arxiv_2308_15201` and verified **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero external megatheorems, and zero open-conjecture hypotheses.

Canonical shared types are reused directly from `Mathlib` and `PaperLib`:
- Planar triangles, Euclidean coordinates, permutations, and affine functionals: `Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))`, `EuclideanSpace ℝ (Fin N)`, `Equiv.Perm (Fin 3)`, `EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ`, `EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ`, `Sym2 (EuclideanSpace ℝ (Fin 2))`.
- Planar triangle geometry and conformal triangular meshes: `PaperLib.Geometry.Euclidean.SimplexMetric`, `PaperLib.Geometry.PlanarTriangulation.Basic`, and `PaperLib.NumericalAnalysis.SimplexSpline.MacroElement` (`SimplexSpline.IsConformalTriangulation`, `SimplexSpline.triDomain`, `SimplexSpline.triVertices`, `SimplexSpline.triEdges`, `SimplexSpline.stdSquareTriangulation`).

Several literal formulas and unstated regularity/boundary hypotheses in `arXiv:2308.15201v1` fail as written under the paper's standing assumptions; each discrepancy has a compiling counterexample on genuine Euclidean/triangle carriers in [`Errata.lean`](Papers/arxiv_2308_15201/Errata.lean), is documented in `## Formalization Notes`, and is formalized in amended form in the main modules.

## Module Structure

- [`CalculusDomains.lean`](Papers/arxiv_2308_15201/CalculusDomains.lean): Euclidean domains (`nonnegOrthant`, `posOrthant`, `unitSimplex3`, `unitSimplex3Edge`, `unitSimplex3Interior`) and multivariate $C^1(\Omega)$ calculus (`IsC1On`, `c1FDeriv`, `extPartialDeriv`, convex within-domain derivatives, and finite planar mesh gluing bridges).
- [`CalculusChainRules.lean`](Papers/arxiv_2308_15201/CalculusChainRules.lean): Univariate $C^1(I)$ calculus (`IsC1OnReal`, `extDerivReal`), boundary-vanishing spaces (`IsC0ZeroOn`, `IsC0OneOn`, `IsC0OneOnReal`), arithmetic closure, and affine/univariate composition chain rules.
- [`BarycentricGeometry.lean`](Papers/arxiv_2308_15201/BarycentricGeometry.lean): Planar determinant `det2`, permutation sets `S3` / `S3Plus`, affine barycentric weights `baryWeight`, derivative weights `derivWeight`, edge parameterizations `edgePoint`, barycentric triple `baryTriple`, zero-sum surjectivity, transversal edge directions `IsTransversalEdgeDirs`, and canonical witness `stdPlanarTriangle` / `stdEdgeDirs`.
- [`Preliminaries.lean`](Papers/arxiv_2308_15201/Preliminaries.lean): Hermite shape functions `PhiShape`, `ThetaShape`, admissibility `IsAdmissibleShapePair`, first-order germs `FirstOrderGerm`, basic triangular interpolant `basicTriInterp`, vertex interpolation characterization, and edge restriction formulas (Section 1 `(1.2)` and Section 2 `(2.1)`–`Lemma 2.8`).
- [`ConvolutionSmoothing.lean`](Papers/arxiv_2308_15201/ConvolutionSmoothing.lean): Explicit $C_0^1(\mathbb{R}_+^3)$ convolution smoothing `smoothChi` using the cubic Hermite cutoff `cutPhi` and averaged convolution `smoothHat`, proving boundary vanishing and normal derivative limits (Section 3, Lemma 3.10).
- [`RsdAlgorithm.lean`](Papers/arxiv_2308_15201/RsdAlgorithm.lean): Generic Reduced Side Derivative (RSD) operator `rsdCorrection` / `rsdInterp`, modifiers `IsRsdMod` (Definition 3.2, Corollary 3.4), RSD rules `IsRsdRuleOn` / `IsRsdRule` (Theorem 3.5, Definition 3.9), existence via convolution smoothing (Corollary 3.12), repaired normal-derivative product construction (Proposition 3.14), degree-4/5 polynomial rules (Examples 3.15(a,b)), and repaired $C^2$ edge-extension existence (Remark 3.16).
- [`MeshSplines.lean`](Papers/arxiv_2308_15201/MeshSplines.lean): Local RSD piece `rsdMeshPiece` and global spline `rsdMeshSpline` over `SimplexSpline.IsConformalTriangulation`, proving global $C^1(\mathbf{D})$ regularity, vertex/edge interpolation, linearity, and a concrete quadratic-data evaluation on `SimplexSpline.stdSquareTriangulation` (Section 3, Definition 3.17).
- [`RangeShift.lean`](Papers/arxiv_2308_15201/RangeShift.lean): Range shift property `HasRangeShift` (Definition 4.1), graph-translation equivariance (Section 1(i)), constant-unit expansions (Remark 4.2), ratio matrix realization (Lemma 4.3), algebraic and partial-derivative characterizations (Proposition 4.4, Lemma 4.6, Corollary 4.7), and verification on the degree-4/5 rules (Example 4.10).
- [`RangeShiftExistence.lean`](Papers/arxiv_2308_15201/RangeShiftExistence.lean): $d$-symmetry `IsDSymmetric` (Definition 4.11), first-two-variable symmetrization `chiSymm` and amended constant-unit formula (Corollary 4.12), and full existence of range-shift RSD rules on $\mathbb{R}_+^3$ via quadratic radial damping (Theorem 4.15).
- [`AffinityInvariance.lean`](Papers/arxiv_2308_15201/AffinityInvariance.lean): Affinity invariance `IsAffineInvariant` (Definition 5.1), reductions to $\lambda_0$ (Remark 5.2), necessary conditions on $\Psi_1 = \Psi_0$ and $\chi_0 = 2\chi_1^{[s]}$ (Lemma 5.3, Corollary 5.7), algebraic core of Proposition 5.9, non-affinity of Examples 3.15(a,b), and components of the degree-6 rule.
- [`AffinityCharacterization.lean`](Papers/arxiv_2308_15201/AffinityCharacterization.lean): Necessary and sufficient barycentric characterization `isAffineInvariant_iff_hasRangeShift_and_chi` (Proposition 5.9), repaired multiplicative criterion `isAffineInvariant_of_hasRangeShift_mul` (Corollary 5.13), degree-6 affine-invariant rule `isAffineInvariant_ex515` (Example 5.15), and global affine reproduction `rsdMeshSpline_affine_of_isAffineInvariant` and `rsdMeshSpline_ex515_stdSquare_affine`.
- [`Errata.lean`](Papers/arxiv_2308_15201/Errata.lean): Compiling counterexamples to literal formulas and omitted hypotheses in `arXiv:2308.15201v1` (`eq11LiteralF0_not_vertex_interp`, `eq11LiteralQuarticH_not_isRsdMod`, `not_exists_contDiff_extension_cuspSlitFun`, `prop314_counterexample`, `not_exists_prod_isRsdRule_tentShape`, `not_exists_prod_isRsdRule_cubicRightShape`, `cor412_literal_eq414_counterexample`, `thm415_literal_proof_formula_counterexample`, `cor513_literal_eq514_ex515_false`, `cor513_literal_eq514_inconsistent`).

## Verification

Root umbrella module `Papers.arxiv_2308_15201` (and all 12 submodules) compiles with zero warnings and zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
