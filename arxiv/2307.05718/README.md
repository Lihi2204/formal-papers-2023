# Formalization of *"Distance Matrices for Conjugate Skew Gain Graphs"* (`arXiv:2307.05718v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of Shahul Hameed K, Ramakrishnan K O, and
Biju K, *"Distance Matrices for Conjugate Skew Gain Graphs"* (`arXiv:2307.05718v1`,
`main.tex`). All definitions, theorems, corollaries, lemmas, and
illustrative examples in Sections 1–5 are verified with zero `sorry`s strictly **under standard Lean
axioms** (`propext`, `Classical.choice`, `Quot.sound`) on canonical `SimpleGraph` and `Matrix`
carriers, importing no external `megatheorem`s. Six local statement, proof-step, and worked-example
discrepancies in `arXiv:2307.05718v1` are formally witnessed by counterexamples and repaired where
needed (see `## Formalization Notes`).

## Formalization Notes

During formalization of Shahul Hameed K, Ramakrishnan K O, and Biju K, *"Distance Matrices for
Conjugate Skew Gain Graphs"* (`arXiv:2307.05718v1`, `main.tex`),
six local discrepancies in intermediate statements, proof steps, and worked numerical spectra
were identified. Every counterexample, disproof, and amended theorem below is formalized and
verified in Lean 4 strictly under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

### 1. Switching Conjugation Order in the Proof of Theorem 4.2 (`main.tex:237`)

- **Compiled source (`main.tex:237`, proof of Theorem 4.2)**:
  For a switching function $\zeta : V \to \mathbb{T}$ and $S = \operatorname{diag}(\zeta(v_j))$,
  the proof writes $D(G^{\varphi^\zeta}) = S D(G^\varphi) S^*$.
- **Note**:
  By the paper's definition of switching at `main.tex:229`,
  $\varphi^\zeta(\overrightarrow{uv}) = \overline{\zeta(u)} \varphi(\overrightarrow{uv}) \zeta(v)$,
  which carries over to shortest walks (`\varphi^\zeta(\overrightarrow{P}_{(u,v)}) = \overline{\zeta(u)} \varphi(\overrightarrow{P}_{(u,v)}) \zeta(v)`, `main.tex:232`).
  Writing $(S)_{uu} = \zeta(u)$ gives $(S^* D(G^\varphi) S)_{uv} = \overline{\zeta(u)} d(u, v) \zeta(v)$,
  whereas $(S D(G^\varphi) S^*)_{uv} = \zeta(u) d(u, v) \overline{\zeta(v)}$ has the opposite
  conjugation order. (The main statement of Theorem 4.2 — similarity of $D(G^\varphi)$ and
  $D(G^{\varphi^\zeta})$ — remains unaffected.)
- **Formalized counterexample and corrected identity (`Papers/arxiv_2307_05718/BalanceMatrix.lean`)**:
  - `Papers.arxiv_2307_05718.csgDistMatrix_conjSkewSwitch_ne_left_conj_right_conjTranspose`
    constructs an explicit $K_2$ witness (`witnessGainFinTwo`, `witnessPotFinTwo`) with
    $D(G^{\varphi^\zeta}) = S^* D(G^\varphi) S \neq S D(G^\varphi) S^*$.
  - `Papers.arxiv_2307_05718.IsConjSkewGain.csgDistMatrix_conjSkewSwitch` establishes the exact
    unitary conjugation identity $D(G^{\varphi^\zeta}) = D_\zeta^* D(G^\varphi) D_\zeta$ in full
    generality.

### 2. Modulus-Only Hypothesis in Theorem 4.6 (`main.tex:260–262`)

- **Compiled source (`main.tex:260–262`, Theorem 4.6)**:
  *"A modulus-wise distance compatible csg $G^{\varphi}$ is balanced if and only if the associated
  csg $K_n^{\varphi'}$ is balanced."*
- **Note**:
  Earlier at `main.tex:239`, the associated complete csg $K_n^{\varphi'}$ is defined using
  $\varphi'(\overrightarrow{uv}) = \varphi_{(u,v)} d(u,v)$ for a *distance-compatible* csg
  (and finite connected $G$, so $d(u,v) \neq 0$ for distinct vertices). When $G^\varphi$ is only
  modulus-wise distance compatible, distinct shortest paths between $u$ and $v$ can disagree in
  argument, so $\varphi^{\max}_{(u,v)} \neq \varphi^{\min}_{(u,v)}$ (`D^{\max} \neq D^{\min}`),
  $\varphi_{(u,v)}$ is ambiguous, and taking $\varphi'(\overrightarrow{uv}) = \varphi^{\max}_{(u,v)} d(u,v)$
  violates conjugate skew symmetry $\varphi'(\overrightarrow{vu}) = \overline{\varphi'(\overrightarrow{uv})}$.
- **Formalized counterexample and adjusted formulation (`Papers/arxiv_2307_05718/BalanceMatrix.lean`)**:
  - `Papers.arxiv_2307_05718.witnessModNotArgCycle4` on `SimpleGraph.cycleGraph 4` satisfies
    `Papers.arxiv_2307_05718.isConjSkewGain_witnessModNotArgCycle4` and
    `Papers.arxiv_2307_05718.isModDistCompat_witnessModNotArgCycle4`, yet violates uniqueness of
    shortest-path gains (`Papers.arxiv_2307_05718.csgMaxDistMatrix_ne_csgMinDistMatrix_witnessModNotArgCycle4`),
    fails the conjugate skew gain condition on $K_4$
    (`Papers.arxiv_2307_05718.not_isConjSkewGain_assocCompleteGain_witnessModNotArgCycle4`), and
    yields a non-Hermitian $D^{\max}(G^\varphi)$
    (`Papers.arxiv_2307_05718.not_isHermitian_csgMaxDistMatrix_witnessModNotArgCycle4`).
  - `Papers.arxiv_2307_05718.IsConjSkewGain.isConjSkewBalanced_iff_top_assocCompleteGain` proves
    the repaired equivalence under full distance compatibility (`IsDistCompat G φ`) and
    connectedness (`G.Connected`), which suffices for Theorem 4.7
    (`Papers.arxiv_2307_05718.IsConjSkewGain.isConjSkewBalanced_and_isModDistCompat_iff`).

### 3. Symmetric Eigenvalue Pairing in the Figure 3 Example (`main.tex:299`)

- **Compiled source (`main.tex:274–299`, Figure 3 spectrum at line 299)**:
  For the 4-vertex diamond distance matrix in Figure 3, the characteristic polynomial is correctly
  given as $\lambda^4 - 16\lambda^2 - 24\lambda - 7$, and the spectrum at `main.tex:299` is
  listed as $\lambda_1 = -\lambda_2 = (-\sqrt{14 - 2^{7/2}} - 3\sqrt{2})/2$ and
  $\lambda_3 = -\lambda_4 = (-\sqrt{14 - 2^{7/2}} + 3\sqrt{2})/2$.
- **Note**:
  Because the linear term $-24\lambda$ is nonzero, the roots cannot occur in $\pm$ pairs. The
  characteristic polynomial factors as
  $$(\lambda^2 + 3\sqrt{2}\,\lambda + (1 + 2\sqrt{2}))(\lambda^2 - 3\sqrt{2}\,\lambda + (1 - 2\sqrt{2})),$$
  whose true roots are $(-3\sqrt{2} \pm \sqrt{14 - 2^{7/2}})/2$ and
  $(3\sqrt{2} \pm \sqrt{14 + 2^{7/2}})/2$. The paper's $\lambda_1$ and $\lambda_4 = -\lambda_3$
  are the two roots of the first quadratic factor, whereas $\lambda_2 = -\lambda_1$ and
  $\lambda_3$ are not roots of $\lambda^4 - 16\lambda^2 - 24\lambda - 7$.
- **Formalized disproofs and exact factorization (`Papers/arxiv_2307_05718/FigureThreeExample.lean`)**:
  - `Papers.arxiv_2307_05718.fig3PaperLambda₂_not_root` and
    `Papers.arxiv_2307_05718.fig3PaperLambda₃_not_root` prove nonzero evaluation of the
    characteristic polynomial at $\lambda_2$ and $\lambda_3$.
  - `Papers.arxiv_2307_05718.fig3PaperProd_ne_charpoly` proves the symmetric product
    $\prod_{i=1}^4 (X - \lambda_i)$ cannot equal the characteristic polynomial.
  - `Papers.arxiv_2307_05718.charpoly_witnessFig3DistMatrix_eq_prod_linear` and
    `Papers.arxiv_2307_05718.roots_charpoly_witnessFig3DistMatrix` verify the exact four roots.

### 4. Omitted Nonzero-Denominator Guard in Lemma 5.1 (`main.tex:304`)

- **Compiled source (`main.tex:303–313`, Lemma 5.1)**:
  States $\sum_{r=1}^{p} r k^r \cos(r\theta) = f(\theta) / g(\theta)$ with
  $g(\theta) = (1 - 2k\cos\theta + k^2)^2$, without excluding $g(\theta) = 0$.
- **Note**:
  The denominator $g(\theta) = (k - 1)^2 + 2k(1 - \cos\theta)$ vanishes whenever $k = 1$ and
  $\cos\theta = 1$ (e.g., at $k = 1, \theta = 0$, where $g(0) = 0$ gives $f(0)/g(0) = 0$ under
  totalized division while $\sum_{r=1}^p r = p(p+1)/2 \neq 0$ for $p \ge 1$). In Theorem 5.2 and
  Corollary 5.3, unbalancedness of $C_n^\varphi$ automatically proves $g(\theta_j) \neq 0$ at every
  shifted cycle angle $\theta_j$.
- **Formalized witness, cleared-denominator identity, and guarded quotient (`Papers/arxiv_2307_05718/OddCycleSum.lean`)**:
  - `Papers.arxiv_2307_05718.sum_mul_pow_mul_cos_ne_div_at_one_zero` witnesses `oddCycleSumDen 1 0 = 0`
    and `∑ r ∈ Icc 1 1, r * 1^r * cos (r * 0) ≠ oddCycleSumNum 1 1 0 / oddCycleSumDen 1 0`.
  - `Papers.arxiv_2307_05718.oddCycleSumDen_mul_sum_cos` proves the unconditional cleared-denominator
    identity $g(\theta) \sum_{r=1}^p r k^r \cos(r\theta) = f(\theta)$ for all $p, k, \theta$, and
    `Papers.arxiv_2307_05718.sum_mul_pow_mul_cos_eq` establishes the quotient formula under the
    exact guard `oddCycleSumDen k θ ≠ 0`.

### 5. "Real Symmetric" Description of $D(C_n^\varphi)$ in the Proof of Theorem 5.2 (`main.tex:345`)

- **Compiled source (`main.tex:345`, proof of Theorem 5.2)**:
  *"The matrix being a real symmetric one, its eigenvalues are real."*
- **Note**:
  For an unbalanced odd cycle $C_n^\varphi$ with $\theta = \arg(\varphi(C_n^\varphi)) \notin \{0, \pi\}$,
  the entries $r k^r e^{\pm i\theta}$ of the switched distance matrix $D(C_n^\varphi)$ displayed at
  `main.tex:336–342` have nonzero imaginary parts, so $D(C_n^\varphi)$ is complex Hermitian
  rather than real symmetric (its eigenvalues are still real because it is Hermitian).
- **Formalized witnesses (`Papers/arxiv_2307_05718/OddCycleSpectrum.lean`)**:
  - `Papers.arxiv_2307_05718.csgDistMatrix_c3_unit_not_real` exhibits $C_3$ with $k = 1$,
    $\theta = \pi/2$, proving $D(C_3^\varphi)$ is Hermitian while $(D(C_3^\varphi)_{0,2}).\mathrm{im} \neq 0$.
  - `Papers.arxiv_2307_05718.csgDistMatrix_c3_unit_not_symmetric` proves
    $D(C_3^\varphi)^{\mathsf{T}} \neq D(C_3^\varphi)$.

### 6. Omitted $k^r$ Factor in the Proof of Theorem 5.2 (`main.tex:346`)

- **Compiled source (`main.tex:346`, proof of Theorem 5.2)**:
  Writes the eigenvalue equation as
  $\lambda = \sum_{r=1}^p r\rho^r + e^{-i\theta}\sum_{r=1}^p r\rho^{n-r}$, omitting the
  edge-modulus weight $k^r$ (which is restored two lines later at `main.tex:348`).
- **Note**:
  For $k \neq 1$, the matrix-vector product $(D(C_n^\varphi) X)_u$ scales entry $r$ by $k^r$, so
  the expression without $k^r$ does not equal an eigenvalue of $D(C_n^\varphi)$.
- **Formalized disproof (`Papers/arxiv_2307_05718/OddCycleSpectrum.lean`)**:
  - `Papers.arxiv_2307_05718.oddCycleLine346_not_eigenvector_c3_k2` proves on $C_3$ with
    $k = 2$, $\theta = \pi/2$ that $2\sqrt{3}$ is the eigenvalue for $X = [\rho, \rho^2, \rho^3]^{\mathsf{T}}$
    whereas the omitted-$k^r$ value $\sqrt{3}$ is not.
  - `Papers.arxiv_2307_05718.oddCycleLine346_eval_charpoly_ne_zero_c3_k2` verifies
    $D(C_3^\varphi).\mathrm{charpoly} = X^3 - 12X$ vanishes at $2\sqrt{3}$ and not at $\sqrt{3}$.

## Source & Attribution

- **Title**: *Distance Matrices for Conjugate Skew Gain Graphs*
- **Author(s)**: Shahul Hameed K, Ramakrishnan K O, Biju K
- **Copyright**: Copyright © 2023 Shahul Hameed K, Ramakrishnan K O, Biju K (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2307.05718 (`arXiv:2307.05718v1`); arXiv math.CO (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Architecture

### Shared Conjugate Skew Gain Foundations (`PaperLib/Combinatorics/SimpleGraph/ConjSkewGain/`)

- [`PaperLib/Combinatorics/SimpleGraph/ConjSkewGain/Defs.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/SimpleGraph/ConjSkewGain/Defs.lean):
  paper-independent theory of conjugate skew gains (`SimpleGraph.IsConjSkewGain`), modulus and
  unit-phase projections (`conjSkewAbs`, `conjSkewUnit`), vertex switching (`conjSkewSwitch`,
  `IsConjSkewSwitchingEquiv`), walk gains (`walkGain`), and switching characterization of balance
  (`IsConjSkewBalanced`, `isConjSkewBalanced_iff_isConjSkewSwitchingEquiv_abs`).
- [`PaperLib/Combinatorics/SimpleGraph/ConjSkewGain/Sachs.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/SimpleGraph/ConjSkewGain/Sachs.lean):
  Hermitian adjacency matrices (`SimpleGraph.hermitianAdjMatrix`), switching conjugation, dicycles
  and elementary Sachs subgraphs (`ConjSkewElemSubgraph`), and the conjugate skew gain Sachs
  coefficient expansion (`skewCharpolyCoeff_hermitianAdjMatrix`).
- [`PaperLib/Combinatorics/SimpleGraph/ConjSkewGain/Cospectrality.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/SimpleGraph/ConjSkewGain/Cospectrality.lean):
  walk-power trace expansion, switching cospectrality, characteristic-polynomial characterization of
  balance (`charpoly_hermitianAdjMatrix_eq_abs_iff`), forest matching-polynomial expansion, and
  Perron–Frobenius spectral-radius rigidity on connected graphs.

### Paper Modules (`Papers/arxiv_2307_05718/`)

- [`DistanceCompatibility.lean`](Papers/arxiv_2307_05718/DistanceCompatibility.lean): Section 2 compatibility predicates and
  complex distance matrices (`D^{max}`, `D^{min}`, `D`), Theorem 3.1, Theorem 3.2, and Figures 1–2.
- [`BlockCompatibility.lean`](Papers/arxiv_2307_05718/BlockCompatibility.lean): Section 3 Theorem 3.3 block characterization
  of distance compatibility via `SimpleGraph.IsBlock` and `blockCutGraph`, plus 2-block witnesses on
  `Fin 5`.
- [`BalanceMatrix.lean`](Papers/arxiv_2307_05718/BalanceMatrix.lean): Section 4 Theorems 4.1–4.4, Lemma 4.5, proof-step
  formalization note (`line 237`), `C₄` counterexample and amended Theorem 4.6, and
  Theorem 4.7.
- [`FigureThreeExample.lean`](Papers/arxiv_2307_05718/FigureThreeExample.lean): Section 4 Figure 3 diamond
  distance matrices, common characteristic polynomial, exact quadratic/linear factorization, true
  four-root spectrum, and line 299 spectrum formalization note.
- [`OddCycleSum.lean`](Papers/arxiv_2307_05718/OddCycleSum.lean): Section 5 Lemma 5.1, unit-gain
  trigonometric simplification, denominator nonvanishing, and shifted Fourier orthogonality.
- [`OddCycleWalks.lean`](Papers/arxiv_2307_05718/OddCycleWalks.lean): shortest-path classification on `cycleGraph (2 * p + 1)`,
  automatic distance compatibility, cycle orientation invariance, and canonical odd-cycle switching.
- [`OddCycleSpectrum.lean`](Papers/arxiv_2307_05718/OddCycleSpectrum.lean): Section 5 Theorem 5.2, Corollary 5.3, concrete
  `C₃`/`C₅` witnesses, and proof-step formalization notes at lines 345–346.

## Source Correspondence

| Source item (`arXiv:2307.05718v1`) | Lean declaration(s) (`Papers.arxiv_2307_05718` / `SimpleGraph`) | Notes |
|:--- |:--- |:--- |
| Sec. 1, Def. 1.1 (`main.tex:138`) & Def. 1.2 (`main.tex:142`) | `SimpleGraph.IsConjSkewGain`, `SimpleGraph.walkGain`, `SimpleGraph.IsConjSkewBalanced` | Shared foundational definitions |
| Sec. 2, Def. 2.1 (`main.tex:147–149`) | `AreArgDistCompat`, `IsArgDistCompat`, `AreModDistCompat`, `IsModDistCompat`, `AreDistCompat`, `IsDistCompat` | Exact path-gain criteria |
| Sec. 2, `(Q1)–(M2)` (`main.tex:151–161`) | `complexToLex`, `maxShortestWalkGain`, `minShortestWalkGain`, `csgMaxDistMatrix`, `csgMinDistMatrix`, `csgDistMatrix`, `IsConjSkewGain.csgMaxDistMatrix_eq_csgMinDistMatrix_iff` | Exact lexicographic matrices |
| Sec. 3, Thm. 3.1 (`main.tex:164`) | `IsConjSkewGain.isArgDistCompat_of_isConjSkewBalanced` | Proved without connectedness or finiteness |
| Sec. 3, Fig. 1 (`main.tex:173–191`) | `diamondGraph`, `witnessArgCompatNotBalanced`, `isArgDistCompat_witnessArgCompatNotBalanced`, `not_isConjSkewBalanced_witnessArgCompatNotBalanced` | Counterexample to converse of Thm. 3.1 |
| Sec. 3, Fig. 2 (`main.tex:192–211`) | `witnessBalancedArgNotModCompat`, `isConjSkewBalanced_witnessBalancedArgNotModCompat`, `isArgDistCompat_witnessBalancedArgNotModCompat`, `not_isModDistCompat_witnessBalancedArgNotModCompat` | Balanced & arg-compatible, not mod-compatible |
| Sec. 3, Thm. 3.2 (`main.tex:212`) | `IsConjSkewGain.isConjSkewBalanced_iff_isArgDistCompat_of_isBipartite` | Generalizes to arbitrary bipartite csgs |
| Sec. 3, Thm. 3.3 (`main.tex:220`) | `IsConjSkewGain.isDistCompat_iff_forall_isBlock`, `witnessDiamondPendant` | Proved without connectedness or finiteness via `blockCutGraph` |
| Sec. 4, Thm. 4.1 (`main.tex:230`) | `areArgDistCompat_conjSkewSwitch_iff`, `areModDistCompat_conjSkewSwitch_iff`, `areDistCompat_conjSkewSwitch_iff`, `isDistCompat_conjSkewSwitch_iff`, `IsConjSkewSwitchingEquiv.isDistCompat_iff` | Switching invariance of compatibility |
| Sec. 4, Thm. 4.2 (`main.tex:234`) | `IsConjSkewGain.csgMaxDistMatrix_eq_csgMinDistMatrix_conjSkewSwitch_iff`, `IsConjSkewGain.csgDistMatrix_conjSkewSwitch`, `IsConjSkewGain.isConjSkewSwitchingEquiv_csgDistMatrix_unitary_conj`, `IsConjSkewGain.charpoly_csgDistMatrix_conjSkewSwitch`, `IsConjSkewGain.eigenvalues_csgDistMatrix_conjSkewSwitch` | Corrects `line 237` order (`S^* D S`; see `## Formalization Notes`) |
| Sec. 4, `K_n^{\varphi'}` (`main.tex:239`) | `toTopHom`, `assocCompleteGain`, `isConjSkewGain_assocCompleteGain`, `hermitianAdjMatrix_top_assocCompleteGain` | Associated complete csg construction |
| Sec. 4, Thm. 4.3 (`main.tex:248`) | `csg_balanced_iff_switchingEquiv_abs` | From `isConjSkewBalanced_iff_isConjSkewSwitchingEquiv_abs` |
| Sec. 4, Thm. 4.4 (`main.tex:251`) | `csg_balanced_iff_hermitianAdjMatrix_cospectral_abs`, `csg_balanced_iff_eigenvalues_hermitianAdjMatrix_eq_abs`, `csg_balanced_iff_spectrum_real_hermitianAdjMatrix_eq_abs` | Charpoly, eigenvalues, and real spectrum |
| Sec. 4, Lem. 4.5 (`main.tex:256`) | `csg_charpoly_coeff_sachs` | Sachs coefficient formula |
| Sec. 4, Thm. 4.6 (`main.tex:260`) | `IsConjSkewGain.isConjSkewBalanced_iff_top_assocCompleteGain`, `witnessModNotArgCycle4`, `not_isConjSkewGain_assocCompleteGain_witnessModNotArgCycle4` | Repaired with `IsDistCompat` & `Connected`; `C₄` counterexample in `## Formalization Notes` |
| Sec. 4, Thm. 4.7 (`main.tex:264`) | `IsConjSkewGain.isConjSkewBalanced_and_isModDistCompat_iff`, `IsConjSkewGain.isConjSkewBalanced_and_isModDistCompat_iff_csgMaxDistMatrix_eq`, `IsConjSkewGain.eigenvalues_csgDistMatrix_eq_abs_of_balanced` | Distance-matrix characterization of balance |
| Sec. 4, Fig. 3 (`main.tex:274–299`) | `witnessFig3`, `csgDistMatrix_witnessFig3_eq`, `charpoly_witnessFig3DistMatrix_eq_prod_linear`, `roots_charpoly_witnessFig3DistMatrix`, `fig3PaperLambda₂_not_root`, `fig3PaperLambda₃_not_root` | Exact 4 roots & `line 299` formalization note in `## Formalization Notes` |
| Sec. 5, Lem. 5.1 (`main.tex:303`) | `oddCycleSumNum`, `oddCycleSumDen`, `oddCycleSumDen_mul_sum_cos`, `sum_mul_pow_mul_cos_eq`, `sum_mul_pow_mul_cos_ne_div_at_one_zero` | Unconditional identity, guarded quotient, and zero-denominator witness in `## Formalization Notes` |
| Sec. 5, Thm. 5.2 (`main.tex:330`) | `IsConjSkewGain.charpoly_csgDistMatrix_cycleGraph_odd`, `IsConjSkewGain.multiset_eigenvalues_csgDistMatrix_cycleGraph_odd`, `IsConjSkewGain.spectrum_real_csgDistMatrix_cycleGraph_odd`, `c5_k2_charpoly_witness` | Includes basepoint/orientation invariance & lines `345–346` disproofs in `## Formalization Notes` |
| Sec. 5, Cor. 5.3 (`main.tex:356`) | `IsConjSkewGain.charpoly_csgDistMatrix_cycleGraph_odd_unit`, `IsConjSkewGain.multiset_eigenvalues_csgDistMatrix_cycleGraph_odd_unit`, `IsConjSkewGain.spectrum_real_csgDistMatrix_cycleGraph_odd_unit` | Unit-gain sine specialization (`k = 1`) |

## Verification

Run the scoped verification checks from the repository root:

```bash
lake build \
  Papers.arxiv_2307_05718.DistanceCompatibility \
  Papers.arxiv_2307_05718.BlockCompatibility \
  Papers.arxiv_2307_05718.BalanceMatrix \
  Papers.arxiv_2307_05718.FigureThreeExample \
  Papers.arxiv_2307_05718.OddCycleSum \
  Papers.arxiv_2307_05718.OddCycleWalks \
  Papers.arxiv_2307_05718.OddCycleSpectrum
lake exe runLinter --no-build \
  Papers.arxiv_2307_05718.DistanceCompatibility \
  Papers.arxiv_2307_05718.BlockCompatibility \
  Papers.arxiv_2307_05718.BalanceMatrix \
  Papers.arxiv_2307_05718.FigureThreeExample \
  Papers.arxiv_2307_05718.OddCycleSum \
  Papers.arxiv_2307_05718.OddCycleWalks \
  Papers.arxiv_2307_05718.OddCycleSpectrum
lake exe module-system \
  Papers.arxiv_2307_05718.DistanceCompatibility \
  Papers.arxiv_2307_05718.BlockCompatibility \
  Papers.arxiv_2307_05718.BalanceMatrix \
  Papers.arxiv_2307_05718.FigureThreeExample \
  Papers.arxiv_2307_05718.OddCycleSum \
  Papers.arxiv_2307_05718.OddCycleWalks \
  Papers.arxiv_2307_05718.OddCycleSpectrum
lake exe axioms \
  --module Papers.arxiv_2307_05718.DistanceCompatibility \
  --module Papers.arxiv_2307_05718.BlockCompatibility \
  --module Papers.arxiv_2307_05718.BalanceMatrix \
  --module Papers.arxiv_2307_05718.FigureThreeExample \
  --module Papers.arxiv_2307_05718.OddCycleSum \
  --module Papers.arxiv_2307_05718.OddCycleWalks \
  --module Papers.arxiv_2307_05718.OddCycleSpectrum
```
