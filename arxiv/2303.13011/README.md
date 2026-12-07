# Formalization of `arXiv:2303.13011v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of:

- **Title**: *The entropy structures of axial products on $\mathbb{N}^d$ and Trees*
- **Authors**: Jung-Chao Ban, Wen-Guei Hu, Guan-Yu Lai
- **Source**: `arXiv:2303.13011v1` (`banaxialextension.tex`)
- **Namespace**: `Papers.arxiv_2303_13011`

## Scope

All compiled definitions, theorems, and remarks in `arXiv:2303.13011v1` (Theorems 2.1, 2.2, 3.1,
3.2, 3.3, 3.4, 4.1, Remark 4.2, and Theorem 4.3) are formalized in Lean 4 using canonical
`Mathlib` (`Real.goldenRatio`, `Real.goldenConj`) and `PaperLib` carriers
(`PaperLib.Dynamics.SymbolicDynamics`: `Subshift`, `MulSubshift`, `admissibleBlocks`,
`wordsOfLength`, `wordsLt`, `oneSidedMarkovShift`, `Matrix.IsZeroOne`, `Matrix.IsIrreducibleNat`,
`Matrix.IsPrimitiveNat`, `prefixBlocks`, `wordComplexity`;
`PaperLib.LinearAlgebra.Matrix.NonnegCyclic`: `Matrix.IsPermutationMatrix`). Every
declaration is proved solely under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with no `sorry`s and no external megatheorem axioms.

Three local statement discrepancies and implicit non-degeneracy conditions in `arXiv:2303.13011v1`
(Theorem 3.2(1), the full root-alphabet condition in Theorem 3.2(2), and the active-alphabet
condition in Theorem 4.3(1)) are documented with formal counterexamples and sharp amended theorems
in `## Formalization Notes`.

## Module Map

| Module | Source Section | Key Declarations |
| --- | --- | --- |
| `Papers/arxiv_2303_13011/Defs.lean` | §§1–4 | `latticeAxialProduct`, `treeAxialProduct`, `latticeAxialSubshift`, `treeAxialSubshift`, `projCard`, `HasLatticeEntropy`, `HasTreeEntropy`, `fullLatticeAxialExtension`, `fullTreeAxialExtension`, `latticeExtensionEntropySet`, `isotropicLatticeExtensionEntropySet`, `treeExtensionEntropySet`, `isotropicTreeExtensionEntropySet`, `IsLatticeTransitive2D`, `HasLatticePeriodicPoint2D`, `IsTreeTransitive2D`, `HasTreePeriodicPoint2D`, `surfaceEntropy`, `kMultiplicativeSystem`, `multiplicativeShift`, `markovCayleyTree`, `goldenMeanAdjMatrix`, `upperTriangularTreeMatrix` |
| `Papers/arxiv_2303_13011/AxialEntropyStructure.lean` | §2.1 (Thm 2.1 Parts 1–3) | `cycleBranchMatrix`, `projCard_latticeRect2D_cycleBranch`, `closure_isotropicLatticeExtensionEntropySet_two_zero`, `closure_latticeExtensionEntropySet_two_zero`, `projCard_treeBall_cycleBranch_one`, `closure_treeExtensionEntropySet_two_zero` |
| `Papers/arxiv_2303_13011/IsotropicTreeGap.lean` | §2.1–2.2 (Thm 2.1 Part 4, Thm 2.2) | `isotropicTreeExtensionEntropySet_two_zero_dichotomy`, `closure_isotropicTreeExtensionEntropySet_two_zero_disjoint_Ioo`, `theorem_2_1`, `isLatticeTransitive2D_isotropic_cycleBranch`, `hasLatticePeriodicPoint2D_isotropic_cycleBranch`, `isTreeTransitive2D_cycleBranch_one`, `hasTreePeriodicPoint2D_cycleBranch_one`, `theorem_2_2_lattice`, `theorem_2_2_tree`, `theorem_2_2` |
| `Papers/arxiv_2303_13011/FullAxialExtension.lean` | §3.1 (Thm 3.1) | `projCard_latticeBox_fullLatticeAxialExtension`, `theorem_3_1_part1`, `projCard_treeBall_fullTreeAxialExtension`, `delta_zero_count_induction_identity`, `hasTreeEntropy_fullTreeAxialExtension`, `theorem_3_1_part2`, `theorem_3_1_part2_one_indexed`, `treeEntropy_fullTreeAxialExtension_self` |
| `Papers/arxiv_2303_13011/ExtensionInfima.lean` | §3.1 (Thm 3.2) | `projCard_mono_of_subset`, `not_exists_projCard_zero_eq_and_one_eq_one`, `treeEntropy_gt_part1_formula_of_projCard_zero_eq`, `theorem_3_2_part1_disproof_full_root_alphabet`, `theorem_3_2_part1_disproof_nonempty_lt`, `theorem_3_2_part1_disproof_nonempty_eq`, `theorem_3_2_part1_repaired`, `constSubshift`, `theorem_3_2_part2`, `theorem_3_2_part2_subalphabet_counterexample`, `theorem_3_2_part3` |
| `Papers/arxiv_2303_13011/SurfaceEntropy.lean` | §3.2 (Thms 3.3–3.4) | `projCard_natBox1D_multiplicativeShift`, `multiplicativeShiftEntropy`, `theorem_3_3_part1`, `theorem_3_3_part2`, `projCard_treeBall_singleFullTreeAxialExtension`, `theorem_3_4_part1`, `theorem_3_4_part2`, `theorem_3_4_part2_d2` |
| `Papers/arxiv_2303_13011/MarkovCayleyChain.lean` | §4 (chain decomposition) | `markovCayleyChainRoots`, `markovCayleyChainLen`, `sum_markovCayleyChainLen_eq_card_ball`, `markovCayleyProjCard_full_left`, `markovCayleyProjCard_full_right` |
| `Papers/arxiv_2303_13011/GoldenMeanTree.lean` | §4 (Thm 4.1, Rem 4.2) | `card_markovCayleySphere_goldenMean`, `card_markovCayleyBall_goldenMean`, `markovCayleyProjCard_goldenMean_full_left`, `markovCayleyProjCard_goldenMean_full_right`, `theorem_4_1_full_left`, `theorem_4_1_full_right`, `theorem_4_1`, `remark_4_2_fullShift`, `remark_4_2_identitySFT`, `remark_4_2_not_coincident` |
| `Papers/arxiv_2303_13011/GeneralTrees.lean` | §4 (Thm 4.3) | `tendsto_sphere_div_ball_of_growthRate`, `markovCayleyEntropyLimsup_gt_subshiftEntropy1D_left`, `markovCayleyEntropyLimsup_gt_subshiftEntropy1D_right`, `theorem_4_3_part1`, `theorem_4_3_part1_subalphabet_counterexample`, `card_markovCayleySphere_upperTriangular`, `markovCayleyProjCard_upperTriangular_full_left`, `hasMarkovCayleyEntropy_upperTriangular_full_left`, `theorem_4_3_part2` |

## Formalization Notes

This document records three local statement adjustments and discrepancies identified while formalizing
Jung-Chao Ban, Wen-Guei Hu, and Guan-Yu Lai, *"The entropy structures of axial products on
$\mathbb{N}^d$ and Trees"*, `arXiv:2303.13011v1` (`banaxialextension.tex`). All three are local to
their respective statements and do not affect any downstream theorem in the paper.

### 1. Theorem 3.2(1) (`banaxialextension.tex:465-466, 472`, `arXiv:2303.13011v1`)

- **Compiled statement**: For $\mathcal{A} = \{0, \dots, k - 1\}$, $d \ge 2$, and $1 \le r \le d$,
  $$\inf h\!\left(E^r \times_{i=1}^{d-r} X_i\right) = \frac{r(d - 1)\log k}{d^2},$$
  where the infimum is taken over all nonempty $\times_{i=1}^{d-r} X_i \subseteq \mathcal{A}^{\mathcal{T}_{d-r}}$.
  The proof (`banaxialextension.tex:472`) asserts $|\mathcal{P}(\Delta_0, \times_{i=1}^{d-r} X_i)| = k$
  and $|\mathcal{P}(\Delta_n, \times_{i=1}^{d-r} X_i)| \ge 1$ for all $n \ge 1$, then invokes
  Theorem 3.1(2).
- **Note**: For any configuration set $Y \subseteq \mathcal{A}^{\mathcal{T}_{d-r}}$ and any
  $n \ge 0$, the inclusion $\Delta_0 \subseteq \Delta_n$ yields the projection monotonicity
  $|\mathcal{P}(\Delta_0, Y)| \le |\mathcal{P}(\Delta_n, Y)|$. Consequently, for $k \ge 2$:
  - Under the proof's condition $|\mathcal{P}(\Delta_0, \times_{i=1}^{d-r} X_i)| = k$, no global
    configuration set $Y$ can have $|\mathcal{P}(\Delta_0, Y)| = k$ and
    $|\mathcal{P}(\Delta_1, Y)| = 1$ (proved in
    `Papers.arxiv_2303_13011.not_exists_projCard_zero_eq_and_one_eq_one`), and every such axial
    product satisfies the strict bound
    $$\frac{r(d - 1)\log k}{d^2} < \frac{r \log k}{d} \le h\!\left(E^r \times_{i=1}^{d-r} X_i\right)$$
    (proved in `Papers.arxiv_2303_13011.treeEntropy_ge_of_projCard_zero_ge` and
    `Papers.arxiv_2303_13011.treeEntropy_gt_part1_formula_of_projCard_zero_eq`). Thus the
    infimum over all axial products with $|\mathcal{P}(\Delta_0, \times_{i=1}^{d-r} X_i)| = k$ is
    $\frac{r \log k}{d} \neq \frac{r(d - 1)\log k}{d^2}$, matching Theorem 3.2(2) (proved in
    `Papers.arxiv_2303_13011.theorem_3_2_part1_disproof_full_root_alphabet`).
  - Conversely, if $|\mathcal{P}(\Delta_0, \times_{i=1}^{d-r} X_i)| = k$ is dropped and only
    nonemptiness is required:
    - When $1 \le r < d$, taking $X_i = \{0^\infty\}$ gives
      $|\mathcal{P}(\Delta_n, \times_{i=1}^{d-r} X_i)| = 1$ for all $n \ge 0$ and hence
      $h(E^r \times_{i=1}^{d-r} X_i) = 0$, so the infimum equals
      $0 \neq \frac{r(d - 1)\log k}{d^2}$ (proved in
      `Papers.arxiv_2303_13011.theorem_3_2_part1_disproof_nonempty_lt`).
    - When $r = d$, the full extension $E^d$ has entropy $\log k$ identically, so the infimum
      equals $\log k \neq \frac{d(d - 1)\log k}{d^2}$ (proved in
      `Papers.arxiv_2303_13011.theorem_3_2_part1_disproof_nonempty_eq`).
- **Repair formalized**: In `Papers/arxiv_2303_13011/ExtensionInfima.lean`,
  `Papers.arxiv_2303_13011.theorem_3_2_part1_repaired` proves the exact infimum
  $\frac{r(d - 1)\log k}{d^2}$ for the entropy series functional `complexityEntropySeries d r c`
  over complexity sequences $c : \mathbb{N} \to \mathbb{N}$ satisfying the proof's stated
  constraints $c(0) = k$ and $1 \le c(n) \le k^{|\Delta_n(\mathcal{T}_{d-r})|}$ for all $n \ge 1$.
  No subsequent theorem in the paper depends on Theorem 3.2(1).

### 2. Theorem 3.2(2) (`banaxialextension.tex:467, 473`, `arXiv:2303.13011v1`)

- **Compiled statement**: For $\mathcal{A} = \{0, \dots, k - 1\}$, $d \ge 2$, and $1 \le r \le d$,
  $$\inf h\!\left(E^r \times_{i=1}^{d-r} X_i\right) = \frac{r \log k}{d},$$
  where the infimum is taken over all subshifts $\times_{i=1}^{d-r} X_i \subseteq \mathcal{A}^{\mathcal{T}_{d-r}}$.
  The proof (`banaxialextension.tex:473`) asserts that if $\times_{i=1}^{d-r} X_i$ is a subshift,
  then $|\mathcal{P}(\Delta_n, \times_{i=1}^{d-r} X_i)| \ge k$ for all $n \ge 0$, and exhibits
  the $k$-point constant subshift $X_1 = \dots = X_{d-r} = \{0^\infty, \dots, (k - 1)^\infty\}$.
- **Note**: Under the literal reading over all nonempty subshifts contained in
  $\mathcal{A}^{\mathcal{T}_{d-r}}$, a subshift can be supported on a strictly smaller subalphabet
  $B \subsetneq \mathcal{A}$. For $1 \le r < d$ and $k \ge 2$, the singleton constant subshift
  $X_i = \{0^\infty\} \subseteq \{0, \dots, k - 1\}^{\mathbb{N}}$ yields a nonempty subshift
  $\times_{i=1}^{d-r} X_i$ with $|\mathcal{P}(\Delta_n, \times_{i=1}^{d-r} X_i)| = 1 < k$ for all
  $n \ge 0$ and $h(E^r \times_{i=1}^{d-r} X_i) = 0$, so the unguarded infimum over all nonempty
  subshift families equals $0 \neq \frac{r \log k}{d}$ (proved in
  `Papers.arxiv_2303_13011.theorem_3_2_part2_subalphabet_counterexample`).
- **Repair formalized**: In `Papers/arxiv_2303_13011/ExtensionInfima.lean`,
  `Papers.arxiv_2303_13011.theorem_3_2_part2` makes explicit the paper's implicit full
  root-alphabet non-degeneracy condition
  $|\mathcal{P}(\Delta_0, \times_{i=1}^{d-r} X_i)| = k$ (equivalently, every symbol of
  $\mathcal{A}$ occurs in the subshift), under which every such family satisfies
  $h(E^r \times_{i=1}^{d-r} X_i) \ge \frac{r \log k}{d}$ and the infimum $\frac{r \log k}{d}$
  is attained by `constSubshift k`.

### 3. Theorem 4.3(1) (`banaxialextension.tex:650-651, 672`, `arXiv:2303.13011v1`)

- **Compiled statement**: If a Markov-Cayley tree $\mathcal{T} \subseteq \mathcal{T}_2$ has growth
  rate $\gamma = \lim_{n \to \infty} \frac{|\mathcal{T}_{n+1}|}{|\mathcal{T}_n|} > 1$, then
  $h(E \times X) > h(X)$ and $h(X \times E) > h(X)$ whenever "$X$ is not a full shift." The proof
  (`banaxialextension.tex:672`) deduces $\log |\mathcal{P}(\mathbb{Z}_1, X)| > h(X)$ from this
  assumption.
- **Note**: Under the literal ambient-alphabet reading "$X \subsetneq \mathcal{A}^{\mathbb{N}}$
  is not the full shift on $\mathcal{A}$", a proper subshift of $\mathcal{A}^{\mathbb{N}}$ can
  still be a full shift on a strictly smaller active subalphabet $B \subsetneq \mathcal{A}$. For
  example, on the full binary tree $M = \begin{pmatrix} 1 & 1 \\ 1 & 1 \end{pmatrix}$ ($\gamma = 2 > 1$),
  the singleton subshift $X = \{0^\infty\} \subsetneq \{0, 1\}^{\mathbb{N}}$ is a nonempty
  shift-invariant proper subshift of $\{0, 1\}^{\mathbb{N}}$ yet satisfies
  $|\mathcal{P}(\mathbb{Z}_n, X)| = 1$ for all $n \ge 1$, so
  $h^{\mathcal{T}_M}(E \times X) = h^{\mathcal{T}_M}(X \times E) = h(X) = 0$ (proved in
  `Papers.arxiv_2303_13011.theorem_4_3_part1_subalphabet_counterexample`).
- **Repair formalized**: Requiring that $X$ is not a full shift on its active alphabet
  $\mathcal{P}(\mathbb{Z}_1, X)$ — i.e., there exists a forbidden word $w_0$ of length $L \ge 1$
  whose letters all appear in $\mathcal{P}(\mathbb{Z}_1, X)$ — implies
  $h(X) < \log |\mathcal{P}(\mathbb{Z}_1, X)|$ (`subshiftEntropy1D_lt_log_wordComplexity_one_of_forbidden`)
  and yields both strict inequalities $h^{\mathcal{T}_M}(E \times X) > h(X)$ and
  $h^{\mathcal{T}_M}(X \times E) > h(X)$ unconditionally for every $2 \times 2$ Markov-Cayley tree
  with $\gamma > 1$ (`Papers.arxiv_2303_13011.theorem_4_3_part1`).

## Source & Attribution

- **Title**: *The entropy structures of axial products on $\mathbb{N}^d$ and Trees*
- **Author(s)**: Jung-Chao Ban, Wen-Guei Hu, Guan-Yu Lai
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2303.13011 (`arXiv:2303.13011v1`); arXiv math.DS (2023)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
