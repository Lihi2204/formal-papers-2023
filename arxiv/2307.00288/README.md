# Miura-like transformations between Bogoyavlensky lattices and inverse spectral problems for band operators (`arXiv:2307.00288v1`)

Complete Lean 4 formalization under standard Lean axioms of Andrey Osipov's paper on
semi-infinite, bi-infinite, and finite Bogoyavlensky lattices, their inverse spectral integration
via non-symmetric band operators, Miura-like transformations in terms of Weyl moment sequences,
standard and non-standard first integrals, and quadratic Hamiltonian structures.

## Formalization Notes

All items below document typographical or index discrepancies in the compiled source
`main.tex` (`arXiv:2307.00288v1`), together with Lean 4
counterexamples and exact amended formulations under standard Lean axioms.

### 1. Normalization Condition `(i)` in the Inverse Moment Criterion (Section 2, Theorem 1)

In Theorem 1 (Section 2), condition `(i)` is stated as

$$S_l^{m,n} = \delta_{m + l r, n}, \qquad n > l r, \qquad l = 0, \dots, \lfloor q/r \rfloor.$$

For general $r, q \ge 1$, this single-inequality range $n > l r$ has two discrepancies:

1. **Failure of sufficiency (`(r, q) = (3, 1)`)**: When $q = 1$ and $n = 0$, the inequality $n > l r$
   is vacuous for every $l \ge 0$, leaving $S_1^{3,1}$ unconstrained even though
   $(M^1)_{2, 0} = a_{2, 0} = 0$ for every $(3, 1)$-band matrix. In
   `Papers.arxiv_2307_00288.theorem1_printed_if_counterexample` (backed by
   `BandOperator.witnessThreeOneBadMoments`), the sequence with $S_0^{1,1} = 1$,
   $S_1^{3,1} = 1$, and all other moments zero satisfies $n > 3 l \implies S_l^{m,n} = \delta_{m+3l,n}$
   and has $\Delta_k = 1 \ne 0$ for all $k \ge 0$, yet is not the moment sequence of any
   $(3, 1)$-band matrix.
2. **Failure of necessity (`(r, q) = (2, 3)`)**: When $r = 2, q = 3, l = 1$, the range $n > 2$
   includes $n = 3$ ($n_0 = 2$ in 0-based indexing) and $m = 2$ ($m_0 = 1$), requiring
   $S_1^{2,3} = \delta_{4,3} = 0$; however, $(M^1)_{1, 2} = a_{1, 2} = 1 \ne 0$. In
   `Papers.arxiv_2307_00288.theorem1_printed_only_if_counterexample` (backed by
   `BandOperator.witnessTwoThree`), a valid $(2, 3)$-band matrix violates $n > 2 l \implies
   S_l^{m,n} = \delta_{m+2l, n}$.

**Amended statement**: Replacing $n > l r$ by the exact upper-triangular region $l = 0 \lor m + l r \le n$
(`BandOperator.IsNormalizedMoments r q S`) restores the exact equivalence for all $r, q \ge 1$
(`Papers.arxiv_2307_00288.theorem1_inverse_moment_criterion`).

### 2. Initial Index Range in the Alternative Inverse Miura Remark (Section 3)

In the remark following eq. (40) in Section 3, the initial index range for the bi-infinite inverse
Miura initialization is printed as $i = I, \dots, I - p + 2$; the intended range matching eq. (35)
is $i = I, \dots, I + p - 2$ (0-based $I \le i < I + (p - 1)$), formalized in
`Papers.arxiv_2307_00288.miuraInverseInt`.

### 3. Denominator Index in the Converse Proof of Theorem 3 (Section 3)

In the proof of the converse part of Theorem 3 (Section 3), the ratio
recovering $a_i(t)$ for $i = 0, \dots, p - 2$ is printed as

$$a_i(t) = \frac{S_{i+1}^{i+2}(t)}{S_{i+1}^{i+1}(t)},$$

whereas $S_{i+1}^{i+1}(t) = 0$ for $p \ge 2$ by the sparsity relation (41). By
Lemma 2 (Section 2), $S_i^{i+1}(t) = a_0(t)\cdots a_{i-1}(t)$ and
$S_{i+1}^{i+2}(t) = a_0(t)\cdots a_i(t)$, so the intended denominator is $S_i^{i+1}(t)$,
formalized in `Papers.arxiv_2307_00288.theorem3_miura_converse`.

### 4. Multi-Residue Row and Column Shifts in Equations (59) and (61), and the Worked $p = 2, N = 4$ Example (Section 4)

For $p \ge 2$, the row finite-rank expansion (57) of row $i_0 = N + 1 + l$
($l = 1, \dots, p$) of the generalized $(p, 1)$-Hankel matrix of $L1_N$ expresses row $i_0$ as a
linear combination of the fixed basis rows $0, \dots, N + 1$ (indices $N + 1 - v$ for
$v = 0, \dots, N + 1$). Consequently, the right-hand side of eq. (59) uses
$\hat k_v = \lfloor (N + 1 - v)/p \rfloor$ and $\hat m_v = \mathrm{rem}(N + 1 - v, p) + 1$
independently of $l = 1, \dots, p$, rather than $\lfloor (N + l - v)/p \rfloor$ and
$\mathrm{rem}(N + l - v, p) + 1$ (which agree with the basis rows only for $l = 1$, and for
$l \ge 2, v = 0$ reference row $N + l \ge N + 2$ itself). Symmetrically, eq. (61) uses
$N + p - v$ rather than $N_v = N + p + l - (v + 1)$ on the right-hand side for $l \ge 2$.

In the worked $p = 2, N = 4$ example (Section 4), specializing eq. (59) writes the
$l = 1$ coefficients $\{a_1 + a_3, -a_0 a_3\}$ also for $l = 2$, yielding
$S_{3+k}^2 = (a_1 + a_3) S_{2+k}^1 - (a_0 a_3) S_k^2$. At $k = 1$ and $a = (1, 1, 2, 1, 1)$, the
left-hand side is $S_4^2 = a_0 a_1 (a_0 + a_2) = 3$ while the right-hand side is
$(a_1 + a_3) S_3^1 - (a_0 a_3) S_1^2 = 2(1) - 1(1) = 1 \ne 3$
(`Papers.arxiv_2307_00288.momentL1Fin_two_four_row2_counterexample`). The general multi-residue
recurrences are formalized in `Papers.arxiv_2307_00288.momentL1Fin_eq_sum_frcDAt` and
`Papers.arxiv_2307_00288.momentL2Fin_eq_sum_frcDTildeAt`.

### 5. Minor Index Typos in the Proofs of Theorem 4 and Proposition (Section 4)

- In the proof of Theorem 4 (Section 4), $\tilde S_{N+1-v}^l$ is printed in place of
  $\tilde S_{N+p-v}^l$ on the penultimate line of the display for $\dot{\tilde S}_{N+p+1}^l$
  (immediately corrected on the right-hand side of the same display).
- In the proof of the Proposition (Section 4), the row index range for $S_k^l = (L1_N^k)_{l-1, 0}$
  is printed as $l = 0, \dots, p$ instead of $l = 1, \dots, p$, and the subsequent step writes
  $k' = 0, \dots, \lfloor (N + 2)/2 \rfloor$ instead of ranging over all rows $0, \dots, N + 1$ of
  the leading $(N + 2) \times (N + 2)$ generalized Hankel submatrix.

### 6. Second Equation of the Worked $p = 2, N = 3$ Lattice (66) (Section 4)

In eq. (66) (Section 4), the second equation is printed as
$\dot b_1 = b_1 (b_2 + b_3 - b_1)$ instead of $\dot b_1 = b_1 (b_2 + b_3 - b_0)$. With $-b_1$ in
place of $-b_0$, the sum $\sum_{i=0}^3 \dot b_i$ equals $b_1(b_0 - b_1)$, which is nonzero at
$b = (1, 2, 1, 1)$ (`Papers.arxiv_2307_00288.sumbFinRhs_two_three_printed_line1245_ne_sum_zero`),
violating conservation of $I_1 = b_0 + b_1 + b_2 + b_3$.

### 7. Coordinate Subscript in the Hamiltonian Equation for (53) (Section 5)

In Section 5, the Hamiltonian equation for eq. (53) at $p = 2$ is printed as
$\dot b_1 = \{H_1^b, b_i\}_2^b$ where $\dot b_i$ is intended (`Papers.arxiv_2307_00288.poissonSumb2_hamSumb1_coord`).

## Source & Attribution

- **Title**: *Miura-like transformations between Bogoyavlensky lattices and inverse spectral problems for band operators*
- **Author(s)**: Andrey Osipov
- **Copyright**: Copyright © 2023 Andrey Osipov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2307.00288 (`arXiv:2307.00288v1`); arXiv math.SP (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

All definitions, lemmas, propositions, theorems, worked examples, and counterexamples are proved
in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Reusable Band-Operator Spectral Library (`PaperLib/Analysis/Spectral/BandOperator/`)**:
  - `PaperLib.Analysis.Spectral.BandOperator.Basic`: Semi-infinite $(r, q)$-band matrices,
    column-finite matrix powers, Weyl moments, generalized $(r, q)$-Hankel matrices and principal
    determinants, and general Hankel determinant product formulas.
  - `PaperLib.Analysis.Spectral.BandOperator.Factorization`: Leading principal submatrix LU
    factorization, unitriangular/nonsingular infinite triangular inverses, and Schur-complement
    determinant identities.
  - `PaperLib.Analysis.Spectral.BandOperator.Inverse`: Shifted generalized Hankel matrices,
    explicit inverse moment reconstruction, solvability and uniqueness criterion for normalized
    $(r, q)$-band matrices, generalized Hankel rank identities, and the sparsity criterion.
  - `PaperLib.Analysis.Spectral.BandOperator.Finite`: Finite $(r, q)$-band matrices, finite
    Weyl moments, finite generalized Hankel rank and determinant criteria, existence and uniqueness
    of finite-rank coefficients (FRC), and characteristic-polynomial identification.
- **Paper Formalization (`Papers/arxiv_2307_00288/`)**:
  - `Papers/arxiv_2307_00288.lean`: Umbrella module re-exporting all eight paper modules.
  - `Papers.arxiv_2307_00288.Defs`: Semi-infinite and bi-infinite multiplicative (`probRhs`) and
    additive (`sumbRhs`) Bogoyavlensky lattices, infinite Lax pairs `(L1, A1)` and `(L2, A2)`,
    commutator identities, Weyl moments, generalized Hankel determinant formulas (Lemma 1), leading
    moments (Lemma 2), and the resolvent Lax equation.
  - `Papers.arxiv_2307_00288.Evolution`: Inverse moment criterion (Theorem 1) with counterexamples
    to the printed single-inequality normalization, sparsity characterization, moment evolution ODEs
    and integral equations, power-series moment evolution, local Banach-space ODE well-posedness on
    $\ell_\infty$, and the inverse-spectral integration theorem (Theorem 2).
  - `Papers.arxiv_2307_00288.Miura`: Direct and inverse Miura-like transformations for
    $r = q = p \ge 2$ on $\mathbb{N}$ and $\mathbb{Z}$, diagonal-transpose similarity of $L1$ and
    $L2$, moment-sequence transformations in both directions (Theorem 3), and generalized Hankel
    determinant transformation formulas.
  - `Papers.arxiv_2307_00288.FiniteLattices`: Open-end finite Bogoyavlensky lattices, finite Lax
    pairs `(L1_N, A1_N)` and `(L2_N, A2_N)`, finite commutator identities, finite moments, and
    finite moment evolution ODEs.
  - `Papers.arxiv_2307_00288.FiniteIntegrals`: Finite generalized Hankel rank, finite-rank
    coefficients $C$, $D$, $\tilde C$, $\tilde D$, conservation of $C$, $D$, and $\tilde C$
    along solutions (Theorem 4), and characteristic-polynomial identification (Proposition).
  - `Papers.arxiv_2307_00288.FiniteMiura`: Direct and inverse finite Miura-like transformations
    between $n_0 + p - 1$ and $n_0$ sites, diagonal-transpose similarity of $L1_{n_0+p-1}$ and
    $L2_{n_0}$, characteristic-polynomial equality, finite moment identities, and conservation
    transfer $C = \tilde C$.
  - `Papers.arxiv_2307_00288.FiniteExample`: Worked $p = 2$ example ($N = 4$ and $N = 3$),
    explicit characteristic polynomials, rank $6$, trace identity $\mathrm{Tr}(L1_4^3)/3$, four
    first integrals $\{I_1, I_2, J_1, J_2\}$, and non-conservation of $\tilde D_2$.
  - `Papers.arxiv_2307_00288.Hamiltonian`: Nonlocal and local quadratic Poisson brackets
    $\{\cdot, \cdot\}_2^a$ and $\{\cdot, \cdot\}_2^b$ at $p = 2$, Hamiltonian representations,
    Miura pullback compatibility, and the third Bogoyavlensky lattice with its Miura map.
  - `## Formalization Notes`: Detailed statement discrepancies and Lean 4 counterexamples.
