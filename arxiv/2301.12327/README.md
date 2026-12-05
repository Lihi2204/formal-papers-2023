# Generalized Ordinal Nash Games: Variational Approach (`arXiv:2301.12327`)

Complete Lean 4 formalization of the paper *Generalized Ordinal Nash Games: Variational Approach* by Orestes Bueno, John Cotrina, and Yboon García (`arXiv:2301.12327`), isolating all declarations inside `namespace Papers.arxiv_2301_12327`.

## Formalization Notes

The notes below record minor typographical omissions and proof edge cases observed in `main.tex` (`arXiv:2301.12327v1`, submitted 2023-01-28) when formalizing the paper in Lean 4.

### 1. Empty Strict Upper Contour Case in the Proof of Theorem 3.6

- **Location**: `main.tex`, proof of Theorem 3.6 (lines 302–311).
- **Observation**: Given a solution $\hat{x} \in \mathrm{SVIP}(T, K)$, the proof argues by contradiction: if $T(\hat{x}) \not\subset N_0(\hat{x})$, then there exists $\nu \in I$ such that $0 \in \mathrm{conv}(N_\nu(\hat{x}) \cap S_\nu(0, 1))$, yielding a convex combination $0 = \sum_{i=1}^m t_i x_i^{*,\nu}$ with $x_i^{*,\nu} \in N_\nu(\hat{x}) \cap S_\nu(0, 1)$ and $t_j \neq 0$, so that $x_j^{*,\nu}, -x_j^{*,\nu} \in N_\nu(\hat{x})$. The proof then states: *"However, since $U_\nu^s(\hat{x})$ is open, this implies that $x_j^{*,\nu} = 0$."*
  When $U_\nu^s(\hat{x}) = \emptyset$, the set $U_\nu^s(\hat{x})$ is open, yet by the paper's definition on line 158 one has $N_\nu(\hat{x}) = \mathbb{R}^{n_\nu}$, so $0 \in \mathrm{conv}(N_\nu(\hat{x}) \cap S_\nu(0, 1))$ actually holds (for example, $0 = \frac{1}{2} e_1 + \frac{1}{2}(-e_1)$ with $e_1, -e_1 \in \mathbb{R}^{n_\nu} \cap S_\nu(0, 1)$ for $n_\nu \ge 1$) without implying $x_j^{*,\nu} = 0$.
- **Resolution**: The statement of Theorem 3.6 is completely unaffected. Suppose $\hat{x}$ is not a generalized ordinal Nash equilibrium. By the Section 2 characterization (`main.tex`, line 132), there exists at least one player $\nu_0 \in I$ such that $U_{\nu_0}^s(\hat{x}) \cap K_{\nu_0}(\hat{x}^{-\nu_0}) \neq \emptyset$. In particular, $U_{\nu_0}^s(\hat{x})$ is both **nonempty** and **open** for that specific player $\nu_0$, which implies $0 \notin \mathrm{conv}(N_{\nu_0}(\hat{x}) \cap S_{\nu_0}(0, 1))$ (`zero_notMem_convexHull_normalCone_inter_sphere_of_isOpen_of_nonempty` in `Defs.lean`) and yields $\hat{x}^{*,\nu_0} \in N_{\nu_0}(\hat{x}) \setminus \{0_{\nu_0}\}$, completing the contradiction in `exists_isGeneralizedOrdinalNashEquilibrium` (`Existence.lean`, lines 443–472).

### 2. Omitted Player Subscript in Theorem 3.6, Condition 3

- **Location**: `main.tex`, Theorem 3.6 (line 292).
- **Observation**: Condition 3 reads *"$U^s(x)$ is convex and open, for all $x \in \mathbb{R}^n$"*, omitting the player subscript $\nu$ present in condition 4 (*"$U_\nu^s$ is lower hemicontinuous"*) and in the proof (line 311).
- **Resolution**: Formalized per player $\nu \in \iota$ as `Convex ℝ (strictUpperContour pref ν x)` and `IsOpen (strictUpperContour pref ν x)` in `exists_isGeneralizedOrdinalNashEquilibrium` (`Existence.lean`, lines 381–382).

### 3. Nonemptiness of the Unit Sphere ($n_\nu \ge 1$) in Proposition 3.4 and Theorem 3.6

- **Location**: `main.tex`, Proposition 3.4 (lines 244–265) and Theorem 3.6 (lines 287–296).
- **Observation**: The correspondence $T(x) = \prod_{\nu \in I} \mathrm{conv}(N_\nu(x) \cap S_\nu(0, 1))$ intersects $N_\nu(x)$ with the unit sphere $S_\nu(0, 1) \subseteq \mathbb{R}^{n_\nu}$. In a zero-dimensional space ($n_\nu = 0$), the unit sphere $S_\nu(0, 1)$ is empty, so $T(x) = \emptyset$.
- **Resolution**: Made explicit via `[∀ ν, Nontrivial (E ν)]` in `sphericalNormalHullMap_nonempty` and `exists_isGeneralizedOrdinalNashEquilibrium` (`Existence.lean`, lines 144, 368), and via `[∀ ν, NeZero (n ν)]` ($n_\nu \ge 1$) in `exists_isGeneralizedOrdinalNashEquilibrium_euclidean` (`Examples.lean`).

### 4. Notational Omission and Repetition in Example 3.7

- **Location**: `main.tex`, Example 3.7 (lines 318 and 324).
- **Observation**:
  1. Line 318 writes *"$x \succeq y$ if, and only if, $x^\nu \geq y^\nu$"*, omitting the player subscript $\nu$ introduced on line 316 (*"consider the relation $\succeq_\nu$ on $\mathbb{R}^2$"*).
  2. Line 324 writes *"$Q_\nu(x) = \{z^\nu \in X_\nu : (z^\nu, x^{-\nu}) \succeq_\nu x, \text{ for all } z^\nu \in X_\nu\}$"*, repeating the bound variable condition inside the set-builder predicate.
- **Resolution**: Formalized as `example3_7_pref ν x y` ($y^\nu \le x^\nu$) and `example3_7_Q ν x` ($\{z \in X_\nu : (z, x^{-\nu}) \succeq_\nu x\}$) in `Examples.lean`.

## Source & Attribution

- **Title**: Generalized Ordinal Nash Games: Variational Approach
- **Authors**: Orestes Bueno, John Cotrina, Yboon García
- **arXiv Identifier**: `arXiv:2301.12327v1` (submitted 2023-01-28, `math.OC`)
- **Source URL**: <https://arxiv.org/abs/2301.12327>
- **License**: CC0 1.0 Universal (Public Domain Dedication), <https://creativecommons.org/publicdomain/zero/1.0/> (legal code: <https://creativecommons.org/publicdomain/zero/1.0/legalcode>)
- **Warranties & Endorsement**: Provided without warranties of any kind; this formalization is an independent adaptation in Lean 4 and implies no endorsement by the original authors.

## Scope

All definitions, propositions, theorems, corollaries, remarks, and examples in `main.tex` are formalized and proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms or external axiomatic postulates. Cited external prerequisites (Donato & Villanacci 2023, Proposition 25; Aliprantis & Border 2006, Theorems 17.28 and 17.35; Shih & Tan 1985, Theorem 4 in finite dimensions via Kakutani's fixed-point theorem) are proved directly in `Papers/arxiv_2301_12327/HemicontinuityQVI.lean`.

## Module Structure

- [`Papers/arxiv_2301_12327.lean`](Papers/arxiv_2301_12327/): Top-level export module importing all submodules.
- [`Papers/arxiv_2301_12327/Defs.lean`](Papers/arxiv_2301_12327/Defs.lean): Joint strategy spaces (`PiLp 2 E`), rival profiles (`RivalProfile`), unilateral strategy updates (`insertStrategy`, `combineStrategy`), ordinal and generalized ordinal Nash equilibria (`IsOrdinalNashEquilibrium`, `IsGeneralizedOrdinalNashEquilibrium`), strict upper contour sets (`strictUpperContour`, $U_\nu^s(x)$), Stampacchia quasivariational inequality solution sets (`svipSet`, $\mathrm{SVIP}(T, K)$), and normal cone correspondences (`normalCone`, `normalConeMap`, `nonzeroNormalConeMap`, `sphericalNormalHullMap`).
- [`Papers/arxiv_2301_12327/VariationalCharacterization.lean`](Papers/arxiv_2301_12327/VariationalCharacterization.lean): Sufficient and necessary quasivariational characterizations (Theorems 3.1 and 3.2) and Example 3.3.
- [`Papers/arxiv_2301_12327/HemicontinuityQVI.lean`](Papers/arxiv_2301_12327/HemicontinuityQVI.lean): Closedness of $N_\nu$ under lower hemicontinuity of $U_\nu^s$, upper hemicontinuity of pointwise convex hulls and finite Cartesian products, and existence of solutions to finite-dimensional Stampacchia quasivariational inequalities.
- [`Papers/arxiv_2301_12327/Existence.lean`](Papers/arxiv_2301_12327/Existence.lean): Regularity and nonemptiness of $T$ (Proposition 3.4), Remark 3.5, main existence theorem for generalized ordinal Nash equilibria (Theorem 3.6), and Arrow–Debreu quasiconcave utility specialization (Corollary 3.8).
- [`Papers/arxiv_2301_12327/Examples.lean`](Papers/arxiv_2301_12327/Examples.lean): Example 3.7 (including equilibrium existence, uniqueness of $(1, 1)$, and non-uniform quasiconcavity of $Q_\nu$) and concrete specializations to $\prod_{\nu \in \iota} \mathbb{R}^{n_\nu}$.
- `## Formalization Notes`: Notes on minor typographical omissions and proof edge cases in `main.tex`.

## Source-to-Lean Correspondence

| Paper Item (`main.tex`) | Lean Declaration(s) in `Papers.arxiv_2301_12327` |
|:--- |:--- |
| Section 2: Induced preferences & Nash equilibrium (lines 113–122) | `RivalProfile`, `rivalOf`, `insertStrategy`, `combineStrategy`, `strictPref`, `inducedPref`, `inducedStrictPref`, `IsOrdinalNashEquilibrium` |
| Section 2: Generalized Nash equilibrium & $U_\nu^s(x)$ (lines 124–133) | `jointConstraint`, `IsGeneralizedOrdinalNashEquilibrium`, `strictUpperContour`, `isGeneralizedOrdinalNashEquilibrium_iff_disjoint_strictUpperContour` |
| Section 3: $\mathrm{SVIP}(T, K)$, $\mathscr{N}_A(x)$, and $N_\nu(x)$ (lines 139–158) | `IsStampacchiaQVISol`, `svipSet`, `normalCone`, `normalConeMap`, `normalConeMap_eq_univ_of_strictUpperContour_eq_empty` |
| Theorem 3.1 (lines 164–185) | `nonzeroNormalConeMap`, `isGeneralizedOrdinalNashEquilibrium_of_mem_svip_nonzeroNormalConeMap` |
| Theorem 3.2 (lines 188–213) | `exists_ne_zero_inner_nonneg_sub_of_disjoint`, `mem_svip_nonzeroNormalConeMap_of_isGeneralizedOrdinalNashEquilibrium` |
| Example 3.3 (lines 217–232) | `example3_3_pref`, `example3_3_X`, `example3_3_K`, `example3_3_isOrdinalNashEquilibrium`, `example3_3_isGeneralizedOrdinalNashEquilibrium`, `example3_3_not_mem_svip` |
| Proposition 3.4 (lines 244–265) | `sphericalNormalHullMap`, `sphericalNormalHullMap_upperHemicontinuous_compact_convex`, `sphericalNormalHullMap_nonempty` |
| Remark 3.5 (lines 267–284) | `lowerHemicontinuous_strictUpperContour_of_isOpen`, `lowerHemicontinuous_strictUpperContour_of_continuous_rep`, `remark3_5_pref`, `remark3_5_not_isOpen_strictPref`, `remark3_5_strictUpperContour_eq`, `remark3_5_lowerHemicontinuous` |
| Theorem 3.6 (lines 287–312) | `exists_isGeneralizedOrdinalNashEquilibrium` |
| Example 3.7 (lines 314–327) | `example3_7_pref`, `example3_7_X`, `example3_7_K`, `example3_7_Q`, `example3_7_exists_equilibrium`, `example3_7_isGeneralizedOrdinalNashEquilibrium_one`, `example3_7_unique_equilibrium`, `example3_7_Q_not_uniform_quasiconcave` |
| Corollary 3.8 (lines 330–332) | `utilityPref`, `exists_isGeneralizedOrdinalNashEquilibrium_of_quasiconcaveOn` |
