# On spectrum of corona product of duplication signed graph and its application (`arXiv:2312.12843`)

> This formalization is of v5 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization under standard Lean axioms of Bishal Sonar and Ravi Srivastava, *On spectrum of corona product of duplication signed graph and its application* (`arXiv:2312.12843`).

## Formalization Notes

The notes below record statement discrepancies and formalization notes encountered when formalizing Bishal Sonar and Ravi Srivastava, *On spectrum of corona product of duplication signed graph and its application*, `arXiv:2312.12843` (`main.tex`). All counterexamples below are constructed on finite simple signed graphs satisfying every standing and local assumption of the corresponding statement in `arXiv:2312.12843`.

---

### 1. Section 3.1, Table 1 (`main.tex`, lines 193–215): Positive and Negative Edge Counts

#### Compiled source statement (`arXiv:2312.12843`)

In Section 3.1 (`main.tex`, lines 193–196), $N_1^+$ and $N_1^-$ are defined as the counts of positively and negatively marked vertices in the duplication signed graph $D\Gamma_1$ (so $N_1^+ = 2 N_u^+$ and $N_1^- = 2 N_u^-$, where $N_u^+, N_u^-$ are the marked vertex counts on $U(\Gamma_1)$). Table 1 (`main.tex`, lines 211–212) states that $\Gamma_1 \circledast \Gamma_2$ has:
- positive edge count $|DE^+| + |U(\Gamma_1)||E_2^+| + N_1^+ N_2^+ + N_1^- N_2^-$,
- negative edge count $|DE^-| + |U(\Gamma_1)||E_2^-| + N_1^+ N_2^- + N_1^- N_2^+$.

#### Note

In $\Gamma_1 \circledast \Gamma_2$, the cross edges connect only the $n_1$ vertices of $U(\Gamma_1)$ (not the $2 n_1$ vertices of $D\Gamma_1$) to the copies of $V(\Gamma_2)$. Hence the cross-edge contributions are $N_u^+ N_2^+ + N_u^- N_2^-$ and $N_u^+ N_2^- + N_u^- N_2^+$, whereas substituting $N_1^\pm = 2 N_u^\pm$ double-counts the cross edges.

#### Counterexamples and amended statements

- **Counterexamples (`Papers/arxiv_2312_12843/Structure.lean`)**:
  - `table1_posEdgeCount_counterexample` shows that for $\Gamma_1 = K_2^+$ and $\Gamma_2 = K_2^+$, $\Gamma_1 \circledast \Gamma_2$ has `8` positive edges whereas the Table 1 formula evaluates to `12`.
  - `table1_negEdgeCount_counterexample` shows that for $\Gamma_1 = K_2^+$ and $\Gamma_2 = K_2^-$, $\Gamma_1 \circledast \Gamma_2$ has `6` negative edges whereas the Table 1 formula evaluates to `10`.
- **Amended statements (`Papers/arxiv_2312_12843/Structure.lean`)**:
  - `posEdgeCount_dupAddVertexCorona` and `negEdgeCount_dupAddVertexCorona` prove the exact counts using the single-copy vertex counts `posVertexCount μ₁` ($N_u^+$) and `negVertexCount μ₁` ($N_u^-$).

---

### 2. Section 3.2.1, Corollary 2 (`main.tex`, lines 382–407): Net Degree $k$ vs. Largest Eigenvalue $\lambda_{21}$

#### Compiled source statement (`arXiv:2312.12843`)

For an $(r, k)$-co-regular signed graph $\Gamma_2$ on $n_2$ vertices with eigenvalues $\lambda_{21} \ge \lambda_{22} \ge \dots \ge \lambda_{2 n_2}$ and multiplicity $p$ of eigenvalue $k$, Corollary 2 lists the $A$-spectrum of $\Gamma_1 \circledast \Gamma_2$ as:
1. $\lambda_{2i}$ repeated $n_1$ times for $i = 2, 3, \ldots, n_2$;
2. the $3 n_1$ roots of $x^3 - k x^2 - (n_2 + \lambda'_{1i}{}^2) x + k \lambda'_{1i}{}^2 = 0$;
3. $k$ with multiplicity $n_1 (p - 1)$.

#### Note

In the proof (`main.tex`, line 393), the source identifies the coronal pole $x = k$ with the largest eigenvalue $\lambda_{21}$. While $k$ is always an eigenvalue of $A(\Gamma_2)$ (with constant canonical marking vector as eigenvector), for a signed graph $k$ need not be the largest eigenvalue $\lambda_{21}$: when $k < \lambda_{21}$ and $p = 1$, deleting $\lambda_{21}$ in item (1) retains $k$ with multiplicity $n_1$ instead of cancelling one copy of $k$ against the pole $x = k$ of $\chi_{A(\Gamma_2)}(x) = n_2 / (x - k)$.

#### Counterexample and amended statements

- **Counterexample (`Papers/arxiv_2312_12843/Applications.lean`)**:
  - `cor1_coRegular_counterexample` takes $\Gamma_1 = K_1$ and $\Gamma_2 = K_2^-$, which is $(1, -1)$-co-regular with eigenvalues $\lambda_{21} = 1 > -1 = k = \lambda_{22}$ ($p = 1$). Deleting $\lambda_{21} = 1$ leaves $-1$ as a predicted eigenvalue of $K_1 \circledast K_2^-$, whereas $\chi_{A(K_1 \circledast K_2^-)}(-1) = -4 \neq 0$.
- **Amended statements (`Papers/arxiv_2312_12843/Spectra.lean`)**:
  - `charpoly_signedAdjMatrix_dupAddVertexCorona_coRegular_div` and `roots_charpoly_dupAddVertexCorona_coRegular` divide `charpoly A(Γ₂)` by `(X - C k)` (equivalently erasing one copy of `k` from `(signedAdjMatrix G₂ σ₂ ℝ).charpoly.roots`).

---

### 3. Section 3.2.1, Corollary 3 (`main.tex`, lines 411–437): Balancedness Hypothesis on $\Gamma_1$

#### Compiled source statement (`arXiv:2312.12843`)

Corollary 3 states that for an arbitrary signed graph $\Gamma_1$ and a signed star $\Gamma_2 = (K_{1, n_2}, \sigma_2, \mu_2)$, the $4 n_1$ non-zero eigenvalues of $\Gamma_1 \circledast \Gamma_2$ are the roots of $x^4 - (2 n_2 + 1 + \lambda_{1i}^2) x^2 - 2 n_2 \mu(v_1) x + n_2 \lambda_{1i}^2 = 0$, where $\lambda_{1i}$ are the eigenvalues of $\Gamma_1$.

#### Note

The proof (`main.tex`, line 423) invokes Corollary 1, which requires $\Gamma_1$ to be balanced so that $\Gamma_1$ and $\Gamma_{1\mu}$ are cospectral. Without balancedness of $\Gamma_1$, the quartic coefficients depend on $\lambda'_{1i}{}^2$ (eigenvalues of $\Gamma_{1\mu}$) rather than $\lambda_{1i}^2$ (eigenvalues of $\Gamma_1$).

#### Counterexample and amended statements

- **Counterexample (`Papers/arxiv_2312_12843/Applications.lean`)**:
  - `cor2_star_unbalanced_counterexample` takes unbalanced $\Gamma_1 = C_4^-$ (having $\lambda_{1i}^2 = 2$ for all $i$, whereas $\Gamma_{1\mu} \sim C_4^+$ has eigenvalues $\{2, 0, 0, -2\}$) and $\Gamma_2 = K_{1,1}^+$: the quartic product formed with $\lambda_{1i}^2 = 2$ evaluates to $16 \neq 0$ at $x = 0$, whereas $0$ is an eigenvalue of $C_4^- \circledast K_{1,1}^+$.
- **Amended statements (`Papers/arxiv_2312_12843/Spectra.lean`)**:
  - `charpoly_signedAdjMatrix_dupAddVertexCorona_star` proves the general factorization using $\lambda'_{1i}$ of $\Gamma_{1\mu}$, and `charpoly_signedAdjMatrix_dupAddVertexCorona_star_of_isBalanced` recovers the formula in terms of $\lambda_{1i}$ under `IsBalanced σ₁`.

---

### 4. Section 3.2.1, Corollary 4(2) (`main.tex`, lines 439–445): Right-Hand $A$-Cospectrality Hypothesis

#### Compiled source statement (`arXiv:2312.12843`)

Corollary 4 assumes $\Gamma_1$ and $\Gamma_2$ are $A(\Gamma_\mu)$-cospectral signed graphs and asserts in item (2) that $\Gamma \circledast \Gamma_1$ and $\Gamma \circledast \Gamma_2$ are $A$-cospectral if $\chi_{A(\Gamma_1)}(x) = \chi_{A(\Gamma_2)}(x)$.

#### Note

By Theorem 3.3, $f(A(\Gamma \circledast \Gamma_j), x)$ has prefactor $f(A(\Gamma_j), x)^n$, which depends on the $A$-characteristic polynomial of $\Gamma_j$ itself rather than on $\Gamma_{j\mu}$. Two signed graphs on the same underlying graph always have balanced $\mu$-signed graphs and hence are automatically $A(\Gamma_\mu)$-cospectral, even when they have equal $A$-coronals and distinct $A$-spectra.

#### Counterexample and amended statements

- **Counterexample (`Papers/arxiv_2312_12843/Applications.lean`)**:
  - `cor3_4_part2_counterexample` equips the $3$-prism $\mathrm{Prism}_6$ with two signatures `prismSig1` and `prismSig2`: their canonical $\mu$-signed graphs are both balanced (hence $A(\Gamma_\mu)$-cospectral) and both have canonical $A$-coronal $6 / (x + 1)$, yet $\chi_{A(K_1 \circledast (\mathrm{Prism}_6, \sigma_1))}(1) \neq \chi_{A(K_1 \circledast (\mathrm{Prism}_6, \sigma_2))}(1)$.
- **Amended statements (`Papers/arxiv_2312_12843/Spectra.lean`)**:
  - `areACospectral_dupAddVertexCorona_right` and `areACospectral_canonicalDupAddVertexCorona_right` prove $A$-cospectrality of $\Gamma \circledast \Gamma_1$ and $\Gamma \circledast \Gamma_2$ when $\Gamma_1$ and $\Gamma_2$ are $A$-cospectral (`AreACospectral G₁ σ₁ G₂ σ₂`) with equal $A$-coronals.

---

### 5. Section 4.1, Proposition 4.1 (`main.tex`, lines 561–567): Co-Regularity and Integrality of $\Gamma_{1\mu}$

#### Compiled source statement (`arXiv:2312.12843`)

Proposition 4.1 states that for a signed graph $\Gamma_1$ and a $k$-net-regular signed graph $\Gamma_2$, $\Gamma_1 \circledast \Gamma_2$ is integral if and only if $\Gamma_{1\mu}$ and $\Gamma_2$ are integral and all roots of $x^3 - k x^2 - (n_2 + \lambda'_{1i}{}^2) x + k \lambda'_{1i}{}^2 = 0$ are integers.

#### Note

1. **Reverse direction**: Corollary 2 requires $\Gamma_2$ to be $(r, k)$-co-regular (both $r$-regular and $k$-net-regular) so that its canonical marking is constant and $\chi_{A(\Gamma_2)}(x) = n_2 / (x - k)$. A $k$-net-regular signed graph that is not $r$-regular can have a different coronal.
2. **Forward direction**: only $\lambda'_{1i}{}^2$ appears in the cubic polynomial, so $\Gamma_1 \circledast \Gamma_2$ can be integral even when $\lambda'_{1i}$ itself is irrational (for example $\lambda'_{1i} = \pm\sqrt{5}$).

#### Counterexamples and amended statements

- **Counterexamples (`Papers/arxiv_2312_12843/Applications.lean`)**:
  - `prop4_1_netRegular_counterexample`: the double star $S_{2,2}$ with negative bridge and positive pendant edges is $1$-net-regular (not $r$-regular) and integral, and $\Gamma_1 = K_1$ gives cubic $x^3 - x^2 - 6x$ with integer roots $\{0, 3, -2\}$, yet $K_1 \circledast S_{2,2}$ has a non-integer root in $(0, 1)$.
  - `prop4_1_forward_counterexample`: $\Gamma_1 = K_{1,5}^+$ has non-integral eigenvalues $\pm\sqrt{5}$, while $\Gamma_2 = (C_4, +-+-)$ is $(2, 0)$-co-regular and integral, and $K_{1,5}^+ \circledast \Gamma_2$ is integral with spectrum $\{0, \pm 2, \pm 3\}$.
- **Amended statements (`Papers/arxiv_2312_12843/Applications.lean`)**:
  - `isIntegralSignedGraph_dupAddVertexCorona_coRegular_iff` and `isIntegralSignedGraph_canonicalDupAddVertexCorona_coRegular_iff` prove the exact equivalence under `IsCoRegular G₂ σ₂ r k` without requiring integrality of $\Gamma_{1\mu}$.

---

### 6. Section 4.1, Proposition 4.2 (`main.tex`, lines 568–574): Star Corona Integrality Hypotheses

#### Compiled source statement (`arXiv:2312.12843`)

Proposition 4.2 states that for a signed graph $\Gamma_1$ and a signed star $\Gamma_2 = (K_{1, n_2}, \sigma_2, \mu_2)$, $\Gamma_1 \circledast \Gamma_2$ is integral if and only if $\Gamma_1$ and $\Gamma_2$ are integral and all roots of $x^4 - (2 n_2 + 1 + \lambda_{1i}^2) x^2 - 2 n_2 \mu(v_1) x + n_2 \lambda_{1i}^2 = 0$ are integers.

#### Note

1. As in Corollary 3, using $\lambda_{1i}$ instead of $\lambda'_{1i}$ requires $\Gamma_1$ to be balanced (`cor2_star_unbalanced_counterexample`).
2. In the forward direction, the non-zero eigenvalues $\pm\sqrt{n_2}$ of $K_{1, n_2}$ cancel against the denominator $x^2 - n_2$ of $\chi_{A(K_{1, n_2})}(x)$ when $n_1 \ge 1$, so $\Gamma_1 \circledast K_{1, n_2}$ can be integral even when $n_2$ is not a square and $\Gamma_2$ is non-integral.

#### Counterexample and amended statements

- **Counterexample (`Papers/arxiv_2312_12843/Applications.lean`)**:
  - `prop4_2_star_counterexample` shows that $K_1 \circledast K_{1,3}^+$ is integral with characteristic polynomial $X^3 (X + 1)(X + 2)(X - 3)$, while $K_{1,3}^+$ has non-integral eigenvalue $\sqrt{3}$.
- **Amended statements (`Papers/arxiv_2312_12843/Applications.lean`)**:
  - `isIntegralSignedGraph_dupAddVertexCorona_star_iff` and `isIntegralSignedGraph_dupAddVertexCorona_star_iff_of_isBalanced` prove the exact integrality equivalence without requiring $\Gamma_1$ or $\Gamma_2$ to be integral.

---

### 7. Section 4.2, Corollary 7 (`main.tex`, lines 622–627): Regularity vs. Co-Regularity with Equal Net Degree

#### Compiled source statement (`arXiv:2312.12843`)

Corollary 7 states that if $\Gamma_1$ and $\Gamma_2$ are two non-cospectral equienergetic $r$-regular signed graphs, then for any signed graph $\Gamma$, $\Gamma \circledast \Gamma_1$ and $\Gamma \circledast \Gamma_2$ are non-cospectral equienergetic.

#### Note

In the proof (`main.tex`, line 626), the source claims that any two $r$-regular signed graphs have equal coronals. For signed graphs, $r$-regularity of the underlying unsigned graph does not determine the net degree $k$ or the canonical marking, so $\chi_{A(\Gamma_1)}(x)$ and $\chi_{A(\Gamma_2)}(x)$ need not coincide and the corona products need not be equienergetic.

#### Counterexample and amended statements

- **Counterexample (`Papers/arxiv_2312_12843/Applications.lean`)**:
  - `cor4_3_1_regular_counterexample` takes two $3$-regular signatures on $\mathrm{Prism}_6$: $\Gamma_1 = (\mathrm{Prism}_6, +)$ (which is $(3, 3)$-co-regular) and $\Gamma_2 = (\mathrm{Prism}_6, \sigma_2)$ (which is not net-regular). Both have energy $E = 8$ and are non-cospectral, yet $E(K_1 \circledast \Gamma_1) < 12 = E(K_1 \circledast \Gamma_2)$.
- **Amended statement (`Papers/arxiv_2312_12843/Applications.lean`)**:
  - `canonicalDupAddVertexCorona_noncospectral_equienergetic_of_isCoRegular` proves the result when $\Gamma_1$ and $\Gamma_2$ have equal order (`Fintype.card V₁ = Fintype.card V₂`), are $(r_1, k)$- and $(r_2, k)$-co-regular with the same net degree $k$, and carry canonical markings (verified jointly on a concrete family in `canonicalDupAddVertexCorona_noncospectral_equienergetic_witness`).

## Source & Attribution

- **Title**: *On spectrum of corona product of duplication signed graph and its application*
- **Author(s)**: Bishal Sonar, Ravi Srivastava
- **Copyright**: Copyright © 2023 Bishal Sonar, Ravi Srivastava (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2312.12843 (`arXiv:2312.12843v5`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

Every definition, structural count, spectral factorization, and application in `main.tex` (`arXiv:2312.12843`) is formalized and proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero imported megatheorems or open-conjecture hypotheses:

1. **Foundations, Harary's Theorem, Duplication Graphs & Corona Products** (`Basic.lean`): defines signed adjacency, Laplacian, and signless Laplacian matrices (`signedAdjMatrix`, `signedLapMatrix`, `signedSignlessLapMatrix`), diagonal switching conjugation (`switchDiagMatrix`), signed degrees and net-/co-regularity (`signedDegree`, `IsNetRegular`, `IsCoRegular`), $A$/$L$/$Q$-cospectrality, vertex markings and $\mu$-signed graphs (`canonicalMarking`, `muSignature`, `canonicalMuSignature`), Harary's balance characterizations (`isBalanced_iff_exists_marking`, `isBalanced_iff_exists_eq_muSignature`, `isBalanced_iff_isSwitchingEquiv_allPositive`), block-symmetric determinants and spectra (`det_fromBlocks_symm_offdiag`, `charpoly_fromBlocks_symm_offdiag`), duplication signed graphs (`duplicationGraph`, `duplicationSignature`, `isBalanced_duplicationSignature`), both duplication corona products (`dupAddVertexCoronaGraph`, `dupVertexCoronaGraph`), and their switching isomorphism (`dupAddVertexCoronaGraph_iso`, `pullback_dupVertexCoronaSig_eq_dupAddVertexCoronaSig`, `isSwitchingEquiv_dupAddVertexCoronaSig_pullback`).
2. **Structural Combinatorics of $\Gamma_1 \circledast \Gamma_2$** (`Structure.lean`): proves vertex counts and exact vertex degrees (`card_coronaVertex`, `degree_dupAddVertexCoronaGraph_u`, `_a`, `_w`), proves the Table 1 total edge count (`edgeCount_dupAddVertexCorona`) and sharp positive/negative edge counts (`posEdgeCount_dupAddVertexCorona`, `negEdgeCount_dupAddVertexCorona`) with counterexamples to the doubled $N_1^\pm$ factor, proves all four Table 2 signed triad counts $T_0, T_1, T_2, T_3$ and total triad count (`signedTriadCount_dupAddVertexCorona_zero`, `_one`, `_two`, `_three`, `triadCount_dupAddVertexCorona`), and establishes the exact unbalance criterion (`HasUnbalancedCrossEdge`, `not_isBalanced_dupAddVertexCoronaSig_iff`).
3. **$A$-, $L$-, and $Q$-Spectra of $\Gamma_1 \circledast \Gamma_2$** (`Spectra.lean`): defines signed $M$-coronals over rational functions (`matrixCoronalAt`, `matrixCoronal`, `signedAdjCoronal`, `signedLapCoronal`, `signedSignlessLapCoronal`), proves the Kronecker coronal identities (`kronecker_coronal_identity`, `coronaCrossCol_mul_inv_kronecker`) and master block-determinant factorization (`det_coronaBlock_eq_prod`), and derives the $A$-characteristic polynomial and spectrum for general $\Gamma_1, \Gamma_2$, balanced $\Gamma_1$, $(r, k)$-co-regular $\Gamma_2$, and signed star $\Gamma_2 = K_{1, n_2}$, as well as the $L$- and $Q$-characteristic polynomials for regular $\Gamma_1$ and all $A$/$L$/$Q$-cospectrality preservation theorems.
4. **Integral and Equienergetic Signed Graphs** (`Applications.lean`): proves sharp necessary and sufficient integrality characterizations for co-regular and star corona products (`isIntegralSignedGraph_dupAddVertexCorona_coRegular_iff`, `isIntegralSignedGraph_dupAddVertexCorona_star_iff`), proves the non-cospectral equienergetic construction (`dupAddVertexCorona_noncospectral_equienergetic`) and its sharp co-regular specialization (`canonicalDupAddVertexCorona_noncospectral_equienergetic_of_isCoRegular`), constructs a concrete joint witness (`canonicalDupAddVertexCorona_noncospectral_equienergetic_witness` on $K_2^+ \circledast C_6^+$ and $K_2^+ \circledast (C_3^+ \sqcup C_3^+)$), and provides compiling counterexamples for all seven source statement discrepancies.

See `## Formalization Notes` for full mathematical details, counterexamples, and adjusted formulations for the seven statement discrepancies in `arXiv:2312.12843`.

## Section-to-Module Mapping

| Paper section (`arXiv:2312.12843`) | Source items (`main.tex`) | Lean module | Key declarations |
|:--- |:--- |:--- |:--- |
| Section 1 (Introduction) | Signed matrices $A, L, Q$, $\mathrm{sdeg}$, net-/co-regularity, canonical marking, switching, $M$-cospectrality | `Papers/arxiv_2312_12843/Basic.lean` | `signedAdjMatrix`, `signedLapMatrix`, `signedSignlessLapMatrix`, `signedDegree`, `IsNetRegular`, `IsCoRegular`, `canonicalMarking`, `switchDiagMatrix_mul_signedAdjMatrix_mul`, `AreACospectral`, `AreLCospectral`, `AreQCospectral` |
| Section 2 (Preliminaries) | Definitions 2.1, 2.2, Theorem 2.1, Lemmas 2.3, 2.4 | `Papers/arxiv_2312_12843/Basic.lean` | `duplicationGraph`, `duplicationSignature`, `muSignature`, `isBalanced_muSignature`, `isBalanced_iff_exists_marking`, `isBalanced_iff_isSwitchingEquiv_allPositive`, `det_fromBlocks_symm_offdiag`, `charpoly_fromBlocks_symm_offdiag`, `isBalanced_duplicationSignature`, `charpoly_signedLapMatrix_duplication` |
| Section 3 (Corona products) | Definitions 3.1, 3.2 ($\Gamma_1 \circledast \Gamma_2$ and $\Gamma_1 \circledcirc \Gamma_2$), Theorem 3.1 | `Papers/arxiv_2312_12843/Basic.lean` | `CoronaVertex`, `dupAddVertexCoronaGraph`, `dupAddVertexCoronaSig`, `dupVertexCoronaGraph`, `dupVertexCoronaSig`, `dupAddVertexCoronaGraph_iso`, `pullback_dupVertexCoronaSig_eq_dupAddVertexCoronaSig`, `isSwitchingEquiv_dupAddVertexCoronaSig_pullback` |
| Section 3.1 (Structural properties) | Vertex order & degrees, Table 1, Table 2, total triads, Theorem 3.2 (unbalance criterion) | `Papers/arxiv_2312_12843/Structure.lean` | `card_coronaVertex`, `degree_dupAddVertexCoronaGraph_u`, `_a`, `_w`, `edgeCount_dupAddVertexCorona`, `posEdgeCount_dupAddVertexCorona`, `negEdgeCount_dupAddVertexCorona`, `signedTriadCount_dupAddVertexCorona_zero`..`_three`, `triadCount_dupAddVertexCorona`, `HasUnbalancedCrossEdge`, `not_isBalanced_dupAddVertexCoronaSig_iff`, `table1_*_counterexample` |
| Section 3.2.1 ($A$-spectra) | Definition 3.3, Eqns. (1)–(3), Theorem 3.3, Corollaries 1, 2, 3, 4 | `Papers/arxiv_2312_12843/Spectra.lean` | `matrixCoronalAt`, `matrixCoronal`, `signedAdjCoronal`, `kronecker_coronal_identity`, `det_coronaBlock_eq_prod`, `charpoly_signedAdjMatrix_dupAddVertexCorona`, `charpoly_signedAdjMatrix_dupAddVertexCorona_of_isBalanced`, `charpoly_signedAdjMatrix_dupAddVertexCorona_coRegular_div`, `roots_charpoly_dupAddVertexCorona_coRegular`, `charpoly_signedAdjMatrix_dupAddVertexCorona_star`, `areACospectral_dupAddVertexCorona_left`, `_right` |
| Section 3.2.2 ($L$- and $Q$-spectra) | Theorem 3.4, Corollary 5, Theorem 3.5, Corollary 6 | `Papers/arxiv_2312_12843/Spectra.lean` | `charpoly_signedLapMatrix_dupAddVertexCorona`, `areLCospectral_dupAddVertexCorona_left`, `_right`, `charpoly_signedSignlessLapMatrix_dupAddVertexCorona`, `areQCospectral_dupAddVertexCorona_left`, `_right` |
| Section 4.1 (Integral signed graphs) | Propositions 4.1 and 4.2 (lines 561–574) | `Papers/arxiv_2312_12843/Applications.lean` | `IsIntegralSignedGraph`, `isIntegralSignedGraph_dupAddVertexCorona_coRegular_iff`, `isIntegralSignedGraph_dupAddVertexCorona_star_iff`, `prop4_1_*_counterexample`, `prop4_2_star_counterexample` |
| Section 4.2 (Equienergetic signed graphs) | Theorem 4.3, Corollary 7 (lines 579–627) | `Papers/arxiv_2312_12843/Applications.lean` | `signedEnergy`, `dupAddVertexCorona_noncospectral_equienergetic`, `canonicalDupAddVertexCorona_noncospectral_equienergetic`, `canonicalDupAddVertexCorona_noncospectral_equienergetic_of_isCoRegular`, `canonicalDupAddVertexCorona_noncospectral_equienergetic_witness`, `cor4_3_1_regular_counterexample` |

## Verification

From the repository root, build and check the umbrella module and its axioms with:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module Papers.arxiv_2312_12843
```
