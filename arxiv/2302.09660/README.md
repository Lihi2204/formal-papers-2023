# Left Invariant $k$-Symplectic Structures on Quadratic Lie Groups (`arXiv:2302.09660v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of **Ilham Ait Brik** and **Mohamed Boucetta**, *On the Existence and Properties of Left Invariant $k$-Symplectic Structures on Lie Groups with Bi-Invariant Pseudo-Riemannian Metric* (`arXiv:2302.09660v1`, 2023), in `namespace Papers.arxiv_2302_09660`.

All declarations in this formalization are verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`). During formalization, we identified that the terminal Proposition 3.2 (`main.tex:798-800`, asserting that $T^*\mathrm{sl}(\mathbb{R}, 2)$ admits no $k$-symplectic structure) is false for $k = 2$: we formalize an explicit 2-symplectic structure on $T^*\mathfrak{sl}(2, \mathbb{R})$, prove the corresponding refutation and sharp $k = 2$ characterization under standard Lean axioms, and prove all sound upstream definitions, general theorems, Lie-group manifold bridges (including the smooth $\mathrm{Osc}_\lambda$ and $\mathrm{Osc}_\lambda \times \mathbb{R}^p$ bridge for Corollary 2.3), and low-dimensional classifications up to dimension 6 (including repairs to Lemma 3.3(2) and the Table 4 entry for $\mathfrak{n}_2(2, 2)$; see `## Formalization Notes`).

## Formalization Notes

- **Paper**: Ilham Ait Brik, Mohamed Boucetta, *On the Existence and Properties of Left Invariant $k$-Symplectic Structures on Lie Groups with Bi-Invariant Pseudo-Riemannian Metric*
- **Source**: https://arxiv.org/abs/2302.09660 (`arXiv:2302.09660v1`, `main.tex`, 2023)

All counterexample, non-vacuity, and amended theorems cited below are proved in `namespace Papers.arxiv_2302_09660` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Refuted Result

### Proposition 3.2 (`main.tex:798-800`, `arXiv:2302.09660v1`)

- **Compiled statement (`main.tex:798-800`)**:
  > *"There is non $k$-symplectic structure on $T^*\mathrm{sl}(\mathbb{R}, 2)$."*
  (This claim is also echoed in the summary list of the Abstract at `main.tex:246` and the Introduction at `main.tex:281`.)
- **Note**:
  While $T^*\mathfrak{sl}(2, \mathbb{R})$ indeed admits no 1-symplectic structure (`Papers.arxiv_2302_09660.isEmpty_oneSymplecticStructure_cotangentSl2`) and no 5-symplectic structure (`Papers.arxiv_2302_09660.isEmpty_fiveSymplecticStructure_cotangentSl2`), it **does** carry a 2-symplectic structure:
  - Taking the 4-dimensional Lie subalgebra
    $$\mathfrak{h} = \mathrm{span}\{e_1, e_3, e_2^*, e_3^*\} \subset T^*\mathfrak{sl}(2, \mathbb{R})$$
    (`Papers.arxiv_2302_09660.sl2FourDegSplit`, corresponding to the fourth model space in `main.tex:710`) together with the exact scalar 2-cocycles
    $$\theta_1(u, v) = (e_3^* + (e_1^*)^* )([u, v]), \qquad \theta_2(u, v) = (e_2^* + (e_3^*)^*)([u, v])$$
    (`exactBilinForm (-ξ₁)` and `exactBilinForm (-ξ₂)` in `cotangentSl2TwoSymplectic`) yields $\dim \mathfrak{h} = 4 = 2 \cdot 2$, $\ker \theta_1 \cap \ker \theta_2 = \{0\}$, and $\theta_1(\mathfrak{h}, \mathfrak{h}) = \theta_2(\mathfrak{h}, \mathfrak{h}) = 0$.
  - In the proof of Proposition 3.2 (`main.tex:825`), for $\mathfrak{h} = \mathrm{span}\{e_1, e_3, e_2^*, e_3^*\}$ with $\mathfrak{h}^\perp = \mathrm{span}\{e_1, e_2^*\}$, the condition $D(\mathfrak{h}) \subseteq \mathfrak{h}^\perp$ is evaluated on $e_1^* \notin \mathfrak{h}$ (`"$D(e_1^*) \in \mathfrak{h}^\perp$ if and only if $D(e_1^*) = 0$"`), which is not required by isotropy of $\mathfrak{h}$. For $X = x_1 e_1 + x_2 e_2 + x_3 e_3 + x_4 e_1^* + x_5 e_2^* + x_6 e_3^*$, one actually has $\mathrm{ad}_X(\mathfrak{h}) \subseteq \mathfrak{h}^\perp$ if and only if $x_2 = 0$ and $x_4 = 0$, leaving a 4-parameter family of admissible inner skew-symmetric derivations whose joint kernel is trivial.
- **Formalized disproof, witness, and sharp characterization (`CotangentSl2.lean`)**:
  - Explicit witness: `Papers.arxiv_2302_09660.cotangentSl2TwoSymplectic`
  - Non-vacuity / existence for $k = 2$: `Papers.arxiv_2302_09660.nonempty_twoSymplecticStructure_cotangentSl2`
  - Negation of universal non-existence: `Papers.arxiv_2302_09660.not_forall_isEmpty_kSymplecticStructure_cotangentSl2`
  - Sharp classification ($\exists$ $k$-symplectic structure on $T^*\mathfrak{sl}(2, \mathbb{R}) \iff k = 2$): `Papers.arxiv_2302_09660.nonempty_kSymplecticStructure_cotangentSl2_iff`
- **Downstream impact**:
  Proposition 3.2 is the final proposition of Section 3 (`main.tex:798-828`); no subsequent lemmas, propositions, theorems, or corollaries in the paper depend on it.

---

### 2. Amended Statement Discrepancies & Clarifications

### 2.1 Lemma 3.3(2) (`main.tex:708-710`, `arXiv:2302.09660v1`)

- **Compiled statement (`main.tex:708-710`)**:
  Asserts that for every 4-dimensional degenerate Lie subalgebra $\mathfrak{h}$ of $T^*\mathrm{sl}(\mathbb{R}, 2)$, there exists $F \in \mathrm{Aut}(\mathrm{sl}(\mathbb{R}, 2))$ such that $T^*F(\mathfrak{h})$ equals one of the four subspaces
  $$\mathbb{R} e_1 \oplus \mathrm{sl}(\mathbb{R}, 2)^*, \quad \mathbb{R} e_3 \oplus \mathrm{sl}(\mathbb{R}, 2)^*, \quad \mathrm{span}\{e_1, e_3, e_1^*, e_2^*\}, \quad \mathrm{span}\{e_1, e_3, e_2^*, e_3^*\}.$$
- **Discrepancies**:
  1. **Non-subalgebra entry**: $\mathrm{span}\{e_1, e_3, e_1^*, e_2^*\}$ is not closed under the Lie bracket of $T^*\mathfrak{sl}(2, \mathbb{R})$ since $[e_1, e_1^*] = 2 e_3^* \notin \mathrm{span}\{e_1, e_3, e_1^*, e_2^*\}$ (`Papers.arxiv_2302_09660.not_lie_mem_span_e1_e3_e1star_e2star`).
  2. **Two omitted orbits**: Neither the elliptic abelian 4-dimensional degenerate subalgebra $\mathbb{R}(e_1 - e_2) \oplus \mathfrak{sl}(2, \mathbb{R})^*$ (`Papers.arxiv_2302_09660.sl2FourDegElliptic`, proved outside all printed orbits in `Papers.arxiv_2302_09660.counterexample_four_dim_degenerate_cotangentSl2`) nor the twisted parabolic 4-dimensional degenerate subalgebra $\mathrm{span}\{e_1, -e_3 + e_1^*, e_2^*, e_3^*\}$ (`Papers.arxiv_2302_09660.sl2FourDegTwisted`, proved outside all printed orbits in `Papers.arxiv_2302_09660.counterexample_four_dim_degenerate_twisted_cotangentSl2`) is conjugate under $T^*\mathrm{Aut}(\mathfrak{sl}(2, \mathbb{R}))$ to any of the three valid Lie subalgebras in the printed list. In the proof of Lemma 3.3(2), the $\dim(\mathfrak{h} \cap \mathfrak{sl}(2, \mathbb{R})) = 1$ branch with generator $e_1 + b e_2$ applies $\mathrm{ad}_{e_1}$ instead of $\mathrm{ad}_{e_1 + b e_2}$ (wrongly forcing $b = 0$ and missing the elliptic orbit $\mathbb{R}(e_1 - e_2) \oplus \mathfrak{sl}(2, \mathbb{R})^*$), and then drops the parameter $\beta$ when passing from $\mathfrak{h}^\perp = \mathrm{span}\{\alpha e_1 + e_2^*, \beta e_1 + \frac{\alpha}{2} e_3 + e_3^*\}$ to $\mathfrak{h}$ (missing the twisted parabolic orbit $\mathrm{span}\{e_1, -e_3 + e_1^*, e_2^*, e_3^*\}$ corresponding to $\alpha = 0$, $\beta \neq 0$).
- **Amended classification (`CotangentSl2.lean`)**:
  `Papers.arxiv_2302_09660.exists_autLift_map_eq_of_finrank_four_degenerate_cotangentSl2` proves that every 4-dimensional degenerate Lie subalgebra of $T^*\mathfrak{sl}(2, \mathbb{R})$ is conjugate via $T^*F$ ($F \in \mathrm{Aut}(\mathfrak{sl}(2, \mathbb{R}))$) to one of the five canonical degenerate Lie subalgebras:
  - `Papers.arxiv_2302_09660.sl2FourDegE1` ($\mathbb{R} e_1 \oplus \mathfrak{sl}(2, \mathbb{R})^*$),
  - `Papers.arxiv_2302_09660.sl2FourDegTwisted` ($\mathrm{span}\{e_1, -e_3 + e_1^*, e_2^*, e_3^*\}$),
  - `Papers.arxiv_2302_09660.sl2FourDegE3` ($\mathbb{R} e_3 \oplus \mathfrak{sl}(2, \mathbb{R})^*$),
  - `Papers.arxiv_2302_09660.sl2FourDegElliptic` ($\mathbb{R}(e_1 - e_2) \oplus \mathfrak{sl}(2, \mathbb{R})^*$), or
  - `Papers.arxiv_2302_09660.sl2FourDegSplit` ($\mathrm{span}\{e_1, e_3, e_2^*, e_3^*\}$).

### 2.2 Table 4 Bracket Entry for $\mathfrak{n}_2(2, 2)$ (`main.tex:909-912`, `arXiv:2302.09660v1`)

- **Compiled entry (`main.tex:909-912`)**:
  Lists $[e_6, e_5] = -t e_4 - e_3$ alongside $[e_6, e_2] = e_2 + t e_3$, $[e_6, e_3] = -t e_2 + e_3$, $[e_6, e_4] = -e_4 + t e_5$, $[e_2, e_4] = -t e_1$, $[e_2, e_5] = e_1$, $[e_3, e_4] = -e_1$, $[e_3, e_5] = -t e_1$.
- **Note**:
  With $[e_6, e_5] = -t e_4 - e_3$, the Jacobi identity fails on $(e_6, e_2, e_5)$ for every $t \in \mathbb{R}$ because $[e_6, [e_2, e_5]] + [e_2, [e_5, e_6]] + [e_5, [e_6, e_2]] = -e_1 \neq 0$ (`Papers.arxiv_2302_09660.not_jacobi_literal_table4_n2`).
- **Repair (`LowDimClassification.lean`)**:
  Using Baum and Kath's double-extension bracket $[e_6, e_5] = -t e_4 - e_5$ (`Papers.arxiv_2302_09660.n2SkewDeriv`, `Papers.arxiv_2302_09660.LieAlgN2`) restores the Jacobi identity and skew-symmetry for the Table 4 metric $\{(1, 6) = (2, 5) = -(3, 4) = 1\}$, and establishes `Papers.arxiv_2302_09660.isEmpty_kSymplecticStructure_n2` for all $t \in \mathbb{R}$ and $k \in \mathbb{N}$.

### 2.3 Table 3 Bracket Entry for $\mathfrak{g}_{1,5}$ (`main.tex:871-872`, `arXiv:2302.09660v1`)

- **Compiled entry (`main.tex:871-872`)**:
  Already prints $[e_2, e_3] = e_1$, $[e_3, e_4] = -e_1$, $[e_5, e_2] = e_3$, $[e_5, e_3] = e_2 - e_4$, $[e_5, e_4] = e_3$ with metric $\{(1, 5) = -(2, 2) = (3, 3) = (4, 4) = 1\}$.
- **Verification (`LowDimClassification.lean`)**:
  No bracket modification is needed for $\mathfrak{g}_{1,5}$: `Papers.arxiv_2302_09660.g15SkewDeriv` and `Papers.arxiv_2302_09660.LieAlgG15` match the printed Table 3 brackets verbatim (explicitly verified in `Papers.arxiv_2302_09660.lieAlgG15_brackets`), satisfy the Jacobi identity and ad-invariance of the metric, and admit no $k$-symplectic structure (`Papers.arxiv_2302_09660.isEmpty_kSymplecticStructure_g15`).

### 2.4 Dimension 5 Prose Note (`main.tex:582`, `arXiv:2302.09660v1`)

- **Compiled sentence (`main.tex:582`)**:
  States that 5-dimensional nilpotent $\mathfrak{g}_{1,5}$ *"has no 5-symplectic structure by virtue of Proposition 2.3."*
- **Formalization note (`LowDimClassification.lean`)**:
  On a 5-dimensional Lie algebra, the dimension relation $5 = r(k + 1)$ with $r, k \ge 1$ forces $r = 1$ and $k = 4$, so Proposition 2.3 (ruling out $(n - 1)$-symplectic structures on non-abelian $n$-dimensional nilpotent quadratic Lie algebras) applies at $k = 4$; `Papers.arxiv_2302_09660.isEmpty_kSymplecticStructure_g15` proves that $\mathfrak{g}_{1,5}$ admits no $k$-symplectic structure for every $k \in \mathbb{N}$.

### 2.5 Boundary Hypothesis $n \ge 2$ in Theorem 2.4 (`main.tex:548-550`, `arXiv:2302.09660v1`)

- **Compiled statement (`main.tex:548-550`)**:
  Asserts without an explicit lower bound on $n$ that $(\mathrm{sl}(n, \mathbb{R}), \mathfrak{h}, \theta_1, \dots, \theta_n)$ is an $n$-symplectic Lie algebra.
- **Note (`DoubleExtensionAndSln.lean`)**:
  For $n < 2$, $\dim \mathfrak{sl}(n, \mathbb{R}) = 0$, whereas a $k$-symplectic structure requires positive dimension $r(k + 1) > 0$. `Papers.arxiv_2302_09660.slnKSymplecticStructure` adds the necessary hypothesis `2 ≤ n`, and `Papers.arxiv_2302_09660.isEmpty_kSymplecticStructure_sl_of_lt_two` proves that $\mathfrak{sl}(n, \mathbb{R})$ admits no $k$-symplectic structure for any $k \in \mathbb{N}$ when $n < 2$.

### 2.6 Oscillator Group Bridge for Corollary 2.3 (`main.tex:515-535`, `arXiv:2302.09660v1`)

- **Smooth Lie-group formulation (`OscillatorLieGroup.lean`)**:
  In addition to the Lie-algebraic formulation (`DoubleExtensionAndSln.lean`), `OscillatorLieGroup.lean` equips Streater's oscillator group `OscGroup n lam` (`main.tex:515-516`) with its smooth Lie-group structure `instLieGroupOscGroup`, identifies `GroupLieAlgebra 𝓘(ℝ, OscModel n) (OscGroup n lam) ≃ₗ⁅ℝ⁆ OscLieAlgebra n lam` (`oscGroupLieAlgebraEquiv`), and establishes non-existence of left-invariant $k$-symplectic structures on `OscGroup n lam`, on any product `OscGroup n lam × K` with an abelian finite-dimensional Lie group `K`, and on `OscGroup n lam × EuclideanMultGroup p` ($\mathrm{Osc}_\lambda \times \mathbb{R}^p$).

### 2.7 Basis Notation in Example 2 (`main.tex:383`, `arXiv:2302.09660v1`)

- **Compiled statement (`main.tex:383`)**:
  Writes $\mathfrak{h}_0 = \mathrm{span}\{h, g\}$ alongside $\theta_1 = e_3^* \wedge e_2^* + b\, e_1^* \wedge e_2^*$ and $\theta_2 = e_1^* \wedge e_2^*$ on $\mathfrak{sl}(2, \mathbb{R})$.
- **Note (`ConstructionsAndExamples.lean`)**:
  In the declared basis $(e_1, e_2, e_3)$ of `main.tex:381`, the unique 2-dimensional subalgebra isotropic for both $\theta_1$ and $\theta_2$ is $\mathrm{span}\{e_1, e_3\}$, formalized in `Papers.arxiv_2302_09660.sl2ExampleTwoSymplectic`.

## Source & Attribution

- **Title**: *On the Existence and Properties of Left Invariant $k$-Symplectic Structures on Lie Groups with Bi-Invariant Pseudo-Riemannian Metric*
- **Author(s)**: Ilham Ait Brik, Mohamed Boucetta
- **Copyright**: Copyright © 2023 Ilham Ait Brik, Mohamed Boucetta (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2302.09660 (`arXiv:2302.09660v1`); arXiv math.DG (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2302_09660/Defs.lean` | Scalar 2-cocycles, $H^2(\mathfrak{g})$, symplectic and $k$-symplectic Lie algebras, quadratic Lie algebras, skew-symmetric derivations $\mathrm{Der}_a(\mathfrak{g})$, and $\mathrm{Der}_a(\mathfrak{g}) / \mathrm{ad}(\mathfrak{g}) \cong H^2(\mathfrak{g})$ |
| `Papers/arxiv_2302_09660/ConstructionsAndExamples.lean` | Cotangent Lie algebras $T^*\mathfrak{g}$, Medina--Revoy double extensions $\delta_A(\mathfrak{g})$, Example 1(1)--(2), and Example 2 on $\mathfrak{sl}(2, \mathbb{R})$ |
| `Papers/arxiv_2302_09660/GeneralTheory.lean` | Jacobson's theorem for injective derivations, Propositions 2.1--2.3, Remark 1, Theorem 2.1, Corollaries 2.1--2.2 (algebraic), and Theorem 2.2 ($H^2(T^*\mathfrak{g}) = 0$) |
| `Papers/arxiv_2302_09660/LieGroupGeometry.lean` | Smooth $k$-symplectic manifolds, left-invariant $k$-symplectic structures on Lie groups, equivalence with Lie-algebra structures, and compact Lie group Corollary 2.2 |
| `Papers/arxiv_2302_09660/DoubleExtensionAndSln.lean` | Theorem 2.3 (double extensions by non-nilpotent skew derivations), Streater oscillator groups and Lie algebras, Corollary 2.3, and Theorem 2.4 ($n$-symplectic structure on $\mathfrak{sl}(n, \mathbb{R})$ for $n \ge 2$, plus $n < 2$ non-existence) |
| `Papers/arxiv_2302_09660/OscillatorLieGroup.lean` | Smooth `LieGroup` instance on `OscGroup`, Lie-algebra isomorphism `GroupLieAlgebra ≃ₗ⁅ℝ⁆ OscLieAlgebra`, and smooth Lie-group Corollary 2.3 on $\mathrm{Osc}_\lambda$ and $\mathrm{Osc}_\lambda \times \mathbb{R}^p$ |
| `Papers/arxiv_2302_09660/CotangentSU2.lean` | Cotangent automorphism lifts $T^*F$, Lemma 3.1(1), Lemma 3.2, and Proposition 3.1 ($T^*\mathfrak{su}(2)$) |
| `Papers/arxiv_2302_09660/CotangentSl2Subalgebras.lean` | Lemma 3.1(2), Lemma 3.3(1), canonical model subalgebras of $T^*\mathfrak{sl}(2, \mathbb{R})$, and counterexamples for Lemma 3.3(2) |
| `Papers/arxiv_2302_09660/CotangentSl2.lean` | Repaired 5-orbit Lemma 3.3(2), explicit 2-symplectic structure on $T^*\mathfrak{sl}(2, \mathbb{R})$, refutation of Proposition 3.2, and sharp $k = 2$ classification |
| `Papers/arxiv_2302_09660/LowDimClassification.lean` | Classification in dimensions 3, 4, 5, and non-nilpotent 6-dimensional double extensions ($\mathrm{osc}(6)$, $\mathfrak{l}_{2,\lambda}$, $\mathfrak{n}_2(2, 2)$--$\mathfrak{n}_6(2, 2)$) + Table 3 verification and Table 4 Jacobi counterexample |
| `Papers/arxiv_2302_09660/SixDimClassification.lean` | Positive 6-dimensional indecomposable classifications for $\mathfrak{n}_1(2, 2)$ ($k \in \{1, 2\}$) and $\mathfrak{so}(3, 1)$ ($k = 2$, including absence of 5D subalgebras) |

## Paper-to-Lean Correspondence

| Paper Item (`main.tex`) | Description | Lean Declarations (`Papers.arxiv_2302_09660.*`) |
|:--- |:--- |:--- |
| Section 2 defs (`main.tex:292-311`) | $k$-symplectic manifolds, left-invariant $k$-symplectic structures, symplectic and $k$-symplectic Lie algebras | `KSymplecticManifoldStructure`, `LeftInvariantKSymplecticStructure`, `SymplecticStructure`, `KSymplecticStructure`, `leftInvariantKSymplecticEquiv`, `leftInvariantKSymplecticEquivDerivation` |
| Example 1(1)--(2) (`main.tex:313-331`) | Abelian $k$-symplectic model and 6-dimensional 3-parameter 2-symplectic model | `abelianKSymplecticStructure`, `exampleSixDimKSymplectic` |
| Section 2 quadratic classes (`main.tex:334-407`) | Quadratic Lie algebras, Killing form, $T^*\mathfrak{g}$, double extension $\delta_A(\mathfrak{g})$, skew-symmetric derivations, eq. (4) $\mathrm{Der}_a(\mathfrak{g}) / \mathrm{ad}(\mathfrak{g}) \cong H^2(\mathfrak{g})$ | `IsQuadraticLieForm`, `instIsQuadraticLieFormKillingForm`, `CotangentLieAlgebra`, `DoubleExt`, `skewDerivations`, `skewDerivationOfCocycle`, `secondCohomologyEquivSkewDerivationsQuot` |
| Proposition 2.1 (`main.tex:370-374`) | Every symplectic quadratic Lie algebra is nilpotent | `isNilpotent_of_injective_derivation`, `isNilpotent_of_symplecticStructure` |
| Example 2 (`main.tex:379-384`) | Explicit 1-parameter family of 2-symplectic structures on $\mathfrak{sl}(2, \mathbb{R})$ | `sl2ExampleTwoSymplectic` |
| Proposition 2.2 (`main.tex:408-424`) | Center obstructions under $H^2(\mathfrak{g}) = 0$ and non-existence when $\dim Z(\mathfrak{g}) = 1$ with nondegenerate center | `isEmpty_kSymplectic_of_subsingleton_h2_of_center_ne_bot`, `skewDerivation_center_eq_zero_of_finrank_eq_one`, `isEmpty_kSymplectic_of_finrank_center_eq_one` |
| Remark 1 (`main.tex:427-431`) | $[\mathfrak{g}, \mathfrak{g}]^\perp = Z(\mathfrak{g})$ and nontrivial center of solvable quadratic Lie algebras | `orthogonal_derivedSeries_one_eq_center`, `center_ne_bot_of_isSolvable_of_nontrivial` |
| Proposition 2.3 (`main.tex:433-438`) | An $n$-dimensional nilpotent quadratic Lie algebra with an $(n - 1)$-symplectic structure is abelian | `isLieAbelian_of_dim_sub_one_symplectic` |
| Theorem 2.1 (`main.tex:442-454`) | Cohomological linear independence of $[\theta_\alpha] \in H^2(\mathfrak{g})$ when $\mathfrak{h}$ is nondegenerate, and degeneracy when $\dim H^2(\mathfrak{g}) < k$ | `KSymplecticStructure.skewDerivation_mem_orthogonal`, `KSymplecticStructure.iInf_ker_skewDerivation_eq_bot`, `KSymplecticStructure.linearIndependent_cohomologyClass`, `KSymplecticStructure.not_nondegenerate_subalg_of_finrank_h2_lt` |
| Corollary 2.1 (`main.tex:459-460`) | Degeneracy of $\mathfrak{h}$ when $H^2(\mathfrak{g}) = 0$ | `KSymplecticStructure.subalg_degenerate_of_subsingleton_h2` |
| Corollary 2.2 (`main.tex:462-464`) | Degeneracy of $\mathfrak{h}$ on semisimple Lie algebras and non-existence of left-invariant $k$-symplectic structures on compact semisimple Lie groups | `KSymplecticStructure.subalg_degenerate_killingForm_of_isSemisimple`, `killingForm_self_neg_of_compact_isSemisimple`, `isEmpty_leftInvariantKSymplecticStructure_of_compact_isSemisimple` |
| Theorem 2.2 (`main.tex:469-480`) | $H^2(T^*\mathfrak{g}) = 0$ for every simple (and Killing-nondegenerate) Lie algebra $\mathfrak{g}$ | `subsingleton_secondCohomology_cotangent_of_isKilling`, `subsingleton_secondCohomology_cotangent_of_isSimple` |
| Theorem 2.3 (`main.tex:483-505`) | $\delta_A(\mathfrak{g}) \times \mathfrak{h}$ admits no $k$-symplectic structure when $\mathfrak{g}, \mathfrak{h}$ are abelian and $A$ is non-nilpotent | `skewDerivation_doubleExt_prod_eVec_eq_zero`, `isEmpty_kSymplecticStructure_doubleExt_prod`, `isEmpty_kSymplecticStructure_doubleExt` |
| Section 2 oscillator models & Corollary 2.3 (`main.tex:510-535`) | Streater oscillator group $\mathrm{Osc}_\lambda$ (with smooth `LieGroup` instance and `GroupLieAlgebra` bridge), oscillator Lie algebra $\mathrm{osc}(\lambda) \cong \delta_A(\mathbb{R}^{2n})$, and non-existence on $\mathrm{osc}(\lambda) \times \mathfrak{h}$ and $\mathrm{Osc}_\lambda \times \mathbb{R}^p$ | `OscGroup`, `instLieGroupOscGroup`, `OscLieAlgebra`, `oscGroupLieAlgebraEquiv`, `oscLieEquivDoubleExt`, `skewDerivation_osc_prod_eZero_eq_zero`, `isEmpty_kSymplecticStructure_osc_prod`, `isEmpty_kSymplecticStructure_osc`, `isEmpty_leftInvariantKSymplecticStructure_oscGroup`, `isEmpty_leftInvariantKSymplecticStructure_oscGroup_prod`, `EuclideanMultGroup`, `isEmpty_leftInvariantKSymplecticStructure_oscGroup_prod_euclidean` |
| Theorem 2.4 (`main.tex:543-565`) | Explicit $n$-symplectic structure on $\mathfrak{sl}(n, \mathbb{R})$ for $n \ge 2$ (and non-existence for $n < 2$) | `slnKSymplecticStructure`, `mem_slnKSymplecticStructure_subalg_iff`, `isEmpty_kSymplecticStructure_sl_of_lt_two` |
| Lemma 3.1(1)--(2) (`main.tex:639-648`) | Orbit representatives under $\mathrm{Aut}(\mathfrak{su}(2))$ and $\mathrm{Aut}(\mathfrak{sl}(2, \mathbb{R}))$ | `exists_aut_su2_eq_smul_e1`, `exists_aut_sl2_mem_span_e1_e2`, `exists_aut_sl2_one_dim`, `exists_aut_sl2_two_dim_subalg` |
| Lemma 3.2 (`main.tex:651-683`) | No 5D subalgebra of $T^*\mathfrak{su}(2)$ and orbit representative $\mathbb{R} e_1 \oplus \mathfrak{su}(2)^*$ for 4D degenerate subalgebras | `not_finrank_eq_five_lieSubalgebra_cotangentSU2`, `exists_autLift_map_eq_of_finrank_four_degenerate_cotangentSU2` |
| Proposition 3.1 (`main.tex:691-704`) | $T^*\mathfrak{su}(2)$ admits no $k$-symplectic structure | `isEmpty_kSymplecticStructure_cotangentSU2` |
| Lemma 3.3(1)--(2) (`main.tex:706-796`) | 5D degenerate orbit and repaired 5-orbit classification of 4D degenerate subalgebras of $T^*\mathfrak{sl}(2, \mathbb{R})$ (including counterexamples to the printed list) | `exists_autLift_map_eq_of_finrank_five_degenerate_cotangentSl2`, `not_lie_mem_span_e1_e3_e1star_e2star`, `counterexample_four_dim_degenerate_cotangentSl2`, `counterexample_four_dim_degenerate_twisted_cotangentSl2`, `exists_autLift_map_eq_of_finrank_four_degenerate_cotangentSl2` |
| Proposition 3.2 (`main.tex:798-828`) | **Refuted** for $k = 2$: explicit 2-symplectic structure on $T^*\mathfrak{sl}(2, \mathbb{R})$ and sharp $k = 2$ equivalence | `cotangentSl2TwoSymplectic`, `nonempty_twoSymplecticStructure_cotangentSl2`, `not_forall_isEmpty_kSymplecticStructure_cotangentSl2`, `isEmpty_oneSymplecticStructure_cotangentSl2`, `isEmpty_fiveSymplecticStructure_cotangentSl2`, `nonempty_kSymplecticStructure_cotangentSl2_iff` |
| Section 3 & Tables 1--4 (`main.tex:573-605, 832-929`) | Classification across dimensions 3, 4, 5, and 6 ($\mathfrak{su}(2)$, $\mathfrak{sl}(2, \mathbb{R})$, $\mathrm{osc}(4, \lambda)$, $\mathfrak{g}_{1,4}$, $\mathfrak{g}_{1,5}$, decomposable products, $\mathrm{osc}(6)$, $\mathfrak{l}_{2,\lambda}$, $\mathfrak{n}_1(2, 2)$--$\mathfrak{n}_6(2, 2)$, and $\mathfrak{so}(3, 1)$) | `isEmpty_kSymplecticStructure_su2`, `nonempty_kSymplecticStructure_sl2_iff`, `isEmpty_kSymplecticStructure_osc4`, `isEmpty_kSymplecticStructure_g14`, `isEmpty_kSymplecticStructure_su2_prod_real`, `isEmpty_kSymplecticStructure_sl2_prod_real`, `lieAlgG15_brackets`, `isEmpty_kSymplecticStructure_g15`, `isEmpty_kSymplecticStructure_osc4_prod_real`, `isEmpty_kSymplecticStructure_g14_prod_real`, `isEmpty_kSymplecticStructure_osc6`, `isEmpty_kSymplecticStructure_l2`, `not_jacobi_literal_table4_n2`, `isEmpty_kSymplecticStructure_n2`, `isEmpty_kSymplecticStructure_n3`, `isEmpty_kSymplecticStructure_n4`, `isEmpty_kSymplecticStructure_n5`, `isEmpty_kSymplecticStructure_n6`, `n1OneSymplecticStructure`, `n1TwoSymplecticStructure`, `nonempty_kSymplecticStructure_n1_iff`, `not_finrank_eq_five_lieSubalgebra_so31`, `so31TwoSymplecticStructure`, `nonempty_kSymplecticStructure_so31_iff` |
