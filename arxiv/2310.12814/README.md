# On Spectrum of Neighbourhood Corona Product of Signed Graphs (`arXiv:2310.12814v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of the mathematical definitions, structural count
formulas, balancedness criteria, matrix coronal identities, characteristic polynomial
factorizations, spectral decompositions, cospectrality families, and worked example of
`arXiv:2310.12814v1`, verified under standard Lean axioms (`propext`, `Classical.choice`, and
`Quot.sound`) with zero external megatheorems or conditional conjecture hypotheses.

## Formalization Notes

All items below refer to the compiled LaTeX source `main.tex` of
`arXiv:2310.12814v1` (submitted 2023-10-19). Each item lists the mathematical discrepancy in
`arXiv:2310.12814v1`, the amended formulation proved in Lean, and the corresponding finite
counterexample theorem in `Papers.arxiv_2310_12814`.

---

### 1. Subsection 2.1 Unbalancedness Criterion (Theorem 2.1, `arXiv:2310.12814v1`, `main.tex:170–180`)

- **Source statement**: For balanced signed graphs $\Gamma_1 = (G_1, \sigma_1, \mu_1)$ and
  $\Gamma_2 = (G_2, \sigma_2, \mu_2)$, the neighbourhood corona $\Gamma_1 * \Gamma_2$ is unbalanced
  if and only if either $\Gamma_1$ or $\Gamma_2$ contains an edge of type (i) positive connecting
  opposite markings, (ii) negative connecting two positive markings, or (iii) negative connecting
  two negative markings.
- **Note**: Absence of edges of types (i)–(iii) in both factors is equivalent to mark
  consistency (`IsMarkConsistent`) in both factors, which indeed implies that $\Gamma_1 * \Gamma_2$
  is balanced (`isBalanced_nbhdCorona_of_not_hasForbiddenBalancedEdge`, contrapositively giving the
  forward implication `hasForbiddenBalancedEdge_of_not_isBalanced_nbhdCorona`). However, the
  converse ("presence of a type (i)–(iii) edge implies $\Gamma_1 * \Gamma_2$ is unbalanced") does
  not hold in general:
  1. If $G_1$ has no edges ($G_1 = \bot$), no cross edges are added, so $\Gamma_1 * \Gamma_2$ is a
     disjoint union of balanced graphs regardless of the markings on $\Gamma_2$.
  2. Even when both $\Gamma_1$ and $\Gamma_2$ are connected, regular, and balanced and carry their
     canonical markings $\mu_i(u) = \prod_{e \in E_u} \sigma_i(e)$, $(C_4, -, +1) * (K_2, +, +1)$
     is balanced (realized by potential $+1$ on even vertices of $C_4$, $-1$ on odd vertices of
     $C_4$, and $(-1)^{i+1}$ on the $i$-th copy of $K_2$), whereas every edge of $(C_4, -, +1)$ is
     a negative edge between two positively marked vertices (type (ii)).
- **Lean repair & counterexamples**:
  - Exact necessary and sufficient condition: `isBalanced_nbhdCorona_iff` and
    `isBalanced_nbhdCorona_iff_of_nonempty_of_ne_bot` (`Structure.lean`).
  - Forward implication: `hasForbiddenBalancedEdge_of_not_isBalanced_nbhdCorona` (`Examples.lean`).
  - Connected regular canonical-marking counterexample:
    `cycleFourCounterexample_isBalanced_nbhdCorona` (`Structure.lean`).
  - Edgeless-base sharpness witness: `botLeft_isBalanced_nbhdCorona_with_forbiddenEdge`
    (`Examples.lean`).

---

### 2. Net-Regular `A`-Coronal in Lemma 2.2 vs. Standing Canonical Marking (`arXiv:2310.12814v1`, `main.tex:79`, `217–240`, `313–320`, `375–387`, `533–538`)

- **Source statements**: Section 1 (`main.tex:79`) adopts the standing canonical vertex marking
  $\mu_\sigma(u) = \prod_{e \in E_u} \sigma(e)$. Lemma 2.2 (`main.tex:217–240`) asserts that for any
  $k$-net-regular signed graph $\Gamma$ on $n$ vertices, $\chi_{A(\Gamma)}(\lambda) = n / (\lambda -
  k)$ (writing in the proof at `main.tex:221–228` that $\mu(\Gamma) = \pm J_{n \times 1}$, or
  $\mathbf{0}_n$ when $r = 0$, whereas $\mu_\sigma$ takes values in $\{+1, -1\}$). Lemmas 2.7 and 2.12
  and Proposition 2.5 state the analogous coronal and spectral formulas for $(r, k)$-co-regular
  signed graphs.
- **Note**: On an $(r, k)$-co-regular signed graph, $d^-(u) = (r - k)/2$ is constant across
  $V$, so the standing canonical marking $\mu_\sigma$ is automatically constant ($\pm \mathbf{1}_n$)
  and Lemmas 2.7 and 2.12 and Proposition 2.5's second-factor coronal hold automatically under the paper's
  standing convention (`main.tex:79`) once $\mu = \mu_\sigma$ is made explicit (with $p \ge 1$ for
  the multiplicity of $k$ in Proposition 2.5(iii) when $V_2 \ne \emptyset$, and `[Nonempty V₂]`
  with constant or canonical marking on $\Gamma_2$). By contrast, **Lemma 2.2
  fails even under the standing canonical marking**: when $\Gamma$ is $k$-net-regular but not
  underlying regular, $d^-(u)$ can vary in parity across $V$, making $\mu_\sigma$ non-constant and
  outside the $k$-eigenspace. Specifically, on the $6$-vertex double-star tree with central bridge
  signed $-1$ and four pendant edges signed $+1$, every vertex has net degree $1$, yet $\mu_\sigma$
  takes $-1$ on the two bridge vertices and $+1$ on the four leaves, giving
  $\chi_{A(\Gamma)}(\mu_\sigma; X) = (6X - 4)/((X - 1)(X + 2)) \ne 6/(X - 1)$. Likewise, if a
  non-canonical marking $\mu \ne \mu_\sigma$ is used on a co-regular graph, the co-regular coronal
  formulas fail as well.
- **Lean repair & counterexamples**:
  - Repaired net-regular / co-regular coronal theorems:
    `coronal_signedAdjMatrix_of_isNetRegular_const` and
    `coronal_signedAdjMatrix_of_isCoRegular_canonical` (`AdjacencySpectrum.lean`), plus explicit
    canonical-marking formulations of Lemmas 2.7, 2.12, and Proposition 2.5
    (`coronal_signedSignlessLapMatrix_of_isCoRegular_canonical`,
    `coronal_signedLapMatrix_of_isCoRegular_canonical`,
    `matrixSpectrum_signedAdjMatrix_nbhdCorona_of_isCoRegular_canonical`, and
    `one_le_card_filter_eigenvalues₀_eq_of_isNetRegular`).
  - Canonical-marking counterexample to Lemma 2.2 on a $1$-net-regular $6$-vertex tree:
    `lemma1_netRegular_canonicalMark_counterexample` (`Counterexamples.lean`) and
    `SimpleGraph.exists_isNetRegular_coronal_canonicalMark_ne` (`SignedSpectrum.lean`).
  - Non-canonical marking sharpness witness on $(P_2, +, (1, -1))$:
    `nonCanonicalMark_pathTwo_coronal_witness` (`Counterexamples.lean`).

---

### 3. Mark Consistency `IsMarkConsistent G₁ σ₁ μ₁` in Schur Factorizations and Left Cospectrality (`arXiv:2310.12814v1`, `main.tex:265–311`, `313–361`, `365–371`, `416–494`, `522–528`, `559–623`, `639–645`)

- **Source statements**: Theorems 2.4, 2.9, and 2.14 (and their specializations in Propositions 2.5,
  2.6, 2.10, 2.11, 2.15, and 2.16 and Corollaries 1(i), 2(i), 3(i)) state characteristic polynomial
  and cospectrality formulas for arbitrary signed graphs $\Gamma_1$ (or $r_1$-regular $\Gamma_1$ for
  $Q, L$). In each proof (`main.tex:293–294`, `453–454`, `597–598`), the off-diagonal product is
  simplified via an identity equivalent to $\phi(\Gamma_1) A(G_1)^2 \phi(\Gamma_1) = A(\Gamma_1)^2$
  (note also that `main.tex:271–273` places $\phi(\Gamma_1)$ adjacent to $A(\Gamma_1)$; with respect
  to the vertex partition (2), the $(u, v_j^i)$ entry has sign $\mu_1(u) \mu_2(v_j)$ when
  $u \sim_{G_1} u_i$, so the off-diagonal blocks are $\mu(\Gamma_2)^T \otimes \phi(\Gamma_1) A(G_1)$
  and $\mu(\Gamma_2) \otimes A(G_1) \phi(\Gamma_1)$, whose Schur product is
  $\phi(\Gamma_1) A(G_1)^2 \phi(\Gamma_1)$).
- **Note**: While $\phi(\Gamma_1) A(G_1) \phi(\Gamma_1) = A(\Gamma_1)$ holds whenever
  $\sigma_1(u, v) = \mu_1(u) \mu_1(v)$ (`IsMarkConsistent G₁ σ₁ μ₁`), for general balanced or
  unbalanced signed graphs under canonical marking, $\phi(\Gamma_1) A(G_1)^2 \phi(\Gamma_1)$ need
  not commute with or equal $A(\Gamma_1)^2$, and its joint spectrum with $A(\Gamma_1)$ is not
  determined by $S(A(\Gamma_1))$ alone. Specifically, let $G_1 = C_4$ with $\sigma_1$ assigning
  $-1$ to two opposite edges and $+1$ to the other two. Then $(C_4, \sigma_1)$ is connected,
  $2$-regular, and balanced (hence $A$-, $Q$-, and $L$-cospectral to $(C_4, +)$), with canonical
  marking $\mu_1 \equiv -1$, yet $(C_4, \sigma_1, -1) * (P_2, +, +1)$ and $(C_4, +, +1) * (P_2, +, +1)$
  have distinct fourth-power traces for $A$ ($360 \ne 616$), $Q$ ($13152 \ne 13408$), and $L$
  ($11616 \ne 11872$).
- **Lean repair & counterexamples**:
  - Unconditional block-Schur formula proved without mark consistency:
    `algebraMap_charpoly_signedAdjMatrix_nbhdCorona_unconditional` (`AdjacencySpectrum.lean`) and
    general block identities in `Basic.lean` (yielding unconditional right cospectrality in
    Corollaries 1(ii), 2(ii), 3(ii): `areACospectral_nbhdCorona_right`,
    `areQCospectral_nbhdCorona_right`, `areLCospectral_nbhdCorona_right`).
  - Eigenvalue-product factorizations and left cospectrality proved under
    `IsMarkConsistent G₁ σ₁ μ₁` in `AdjacencySpectrum.lean` and `LaplacianSpectrum.lean`.
  - Counterexamples on $C_4 * P_2$: `not_areACospectral_cycleFour_nbhdCorona_pathTwo`,
    `not_areQCospectral_cycleFour_nbhdCorona_pathTwo`,
    `not_areLCospectral_cycleFour_nbhdCorona_pathTwo`, and
    `thm1_to_3_unconditional_counterexample` (`Counterexamples.lean`).

---

### 4. Regularity of Left Factors in Corollaries 2(i) and 3(i) and Propositions 2.11 and 2.16 (`arXiv:2310.12814v1`, `main.tex:496–503`, `522–528`, `625–632`, `639–645`)

- **Source statements**: Propositions 2.11 and 2.16 introduce $\Gamma_1$ in their opening sentence as
  "any signed graph on $n_1$ nodes" while referencing $r_1$ throughout the conclusion; Corollaries
  2(i) and 3(i) state that if $\Gamma_1$ and $\Gamma_2$ are $Q$-cospectral (respectively
  $L$-cospectral), then $\Gamma_1 * \Gamma$ and $\Gamma_2 * \Gamma$ are $Q$-cospectral
  (respectively $L$-cospectral) without assuming regularity.
- **Note**: Theorem 2.9 and Theorem 2.14 explicitly assume $r_1$-regularity of the first factor.
  Without regularity, even all-positive mark-consistent $Q$-cospectral graphs ($K_{1,3}$ vs
  $K_1 \sqcup K_3$) fail to have $Q$-cospectral neighbourhood coronas with $K_1$
  ($\mathrm{tr}(Q^3) = 450 \ne 420$), and non-regular all-positive mark-consistent $L$-cospectral
  $6$-vertex graphs fail to have $L$-cospectral neighbourhood coronas with $K_1$
  ($\mathrm{tr}(L^3) = 1452 \ne 1422$).
- **Lean repair & counterexamples**:
  - Amended statements with `IsRegularOfDegree`:
    `charpoly_signedSignlessLapMatrix_nbhdCorona_starGraph`,
    `charpoly_signedLapMatrix_nbhdCorona_starGraph`, `areQCospectral_nbhdCorona_left`, and
    `areLCospectral_nbhdCorona_left` (`LaplacianSpectrum.lean`).
  - Non-regular counterexamples: `cor2i_irregular_Q_counterexample` and
    `cor3i_irregular_L_counterexample` (`Counterexamples.lean`).

---

### 5. Shifted Pole and Eigenvalue Multiplicity in Propositions 2.10(iii) and 2.15 (`arXiv:2310.12814v1`, `main.tex:469–494`, `613–623`)

- **Source statements**:
  1. Proposition 2.10(iii) (`main.tex:474`) and Proposition 2.15(iii) (`main.tex:618`) list the remaining
     $n_1(p - 1)$ eigenvalues of $Q(\Gamma_1 * \Gamma_2)$ and $L(\Gamma_1 * \Gamma_2)$ as
     $2 r_2 + k_2$.
  2. Proposition 2.15 (`main.tex:614`) defines $p$ as the multiplicity of $(r_2 + k_2)$ in
     $L(\Gamma_2)$, whereas part (ii) (`main.tex:617`) excludes $\beta_i \ne r_2 - k_2$.
- **Note**:
  1. By Lemma 2.7, $\chi_{Q(\Gamma_2)}(x - r_1) = n_2 / (x - r_1 - r_2 - k_2)$, whose pole is
     $x = r_1 + r_2 + k_2$ (not $2 r_2 + k_2$, which only coincides when $r_1 = r_2$). Similarly,
     by Lemma 2.12, $\chi_{L(\Gamma_2)}(x - r_1) = n_2 / (x - r_1 - r_2 + k_2)$, whose pole is
     $x = r_1 + r_2 - k_2$ (confirmed by the paper's own worked example at `main.tex:665`, which
     computes $2 + 2 = 4$ on the shifted non-pole eigenvalue and $p - 1 = 0$ on the pole).
  2. For $L(\Gamma_2)$, the coronal pole corresponds to the eigenvalue $r_2 - k_2$ of $L(\Gamma_2)$
     (attained on the constant canonical marking vector), not $r_2 + k_2$.
- **Lean repair & counterexamples**:
  - Repaired spectrum theorems:
    `matrixSpectrum_signedSignlessLapMatrix_nbhdCorona_of_isCoRegular_canonical` and
    `matrixSpectrum_signedLapMatrix_nbhdCorona_of_isCoRegular_canonical` (`LaplacianSpectrum.lean`).
  - Pole counterexample on $(C_3, +, +1) * (K_2 \sqcup K_2, +, +1)$ ($2 r_2 + k_2 = 3 \notin S(Q), S(L)$):
    `prop3_prop5_pole_counterexample` (`Counterexamples.lean`).
  - Multiplicity discrepancy witness on $(K_3 \sqcup K_3, -)$ ($\mathrm{mult}_L(r_2 + k_2) = 0 \ne 2 = \mathrm{mult}_L(r_2 - k_2)$):
    `prop5_multiplicity_zero_witness` (`Counterexamples.lean`).

---

### 6. Star `L`-Coronal Sign in Lemma 2.13 and Star `Q`/`L` Cubics in Propositions 2.11 and 2.16 (`arXiv:2310.12814v1`, `main.tex:496–518`, `540–557`, `625–635`)

- **Source statements**:
  1. Lemma 2.13 (`main.tex:541–542`) states the signed star $L$-coronal on $K_{1,n}$ ($d(v_1) = n$) as
     $\chi_{L(\Gamma)}(\lambda) = \frac{(n+1)\lambda - (n^2 + 1) + 2n\mu(v_1)}{\lambda(\lambda - (n+1))}$,
     matching Lemma 2.8 verbatim with $+2n\mu(v_1)$.
  2. Propositions 2.11(ii) (`main.tex:500`, `512–513`) and 2.16(ii) (`main.tex:629`) write the cubic
     equation starting from $x - n r_1 - \alpha_i - \chi(x - r_1)(\alpha_i - r_1)^2 = 0$, using leaf
     count $n$ instead of second-factor order $n_2 = n + 1$ in the $n_2 r_1$ term of Theorems 2.9 and 2.14
     (producing $- n r_1^3 - (n+1) n r_1^2$ instead of $-(n+1) r_1^3 - (n+1)^2 r_1^2$, etc.) and
     using the $+2n\mu_2(v_1)$ sign in Proposition 2.16(ii).
- **Note**:
  1. Using the diagonal matrix $X = \mathrm{diag}(\frac{(\lambda - 1)\mu(v_1) - n}{\mu(v_1)}, \lambda - n - \mu(v_1), \dots)$
     correctly given in the proof of Lemma 2.13 (`main.tex:556`), one computes
     $\mu^T X \mu = (\lambda - 1) - n \mu(v_1) + n(\lambda - n - \mu(v_1)) = (n + 1)\lambda - (n^2 + 1) - 2n\mu(v_1)$
     (minus sign on $2n\mu(v_1)$).
  2. Because $|V(K_{1,n})| = n + 1$, Theorems 2.9 and 2.14 shift the diagonal block by
     $n_2 r_1 = (n + 1) r_1$, not $n r_1$; substituting $n_2 = n + 1$ and the amended Lemma 2.13 sign
     yields the true cubic factor `starQLCubic` (with `c = +2n\mu_2(v_1)` for $Q$ and
     `c = -2n\mu_2(v_1)` for $L$).
- **Lean repair & counterexamples**:
  - Repaired star $L$-coronal: `SimpleGraph.coronal_signedLapMatrix_starGraph_canonicalMark`
    (`SignedSpectrum.lean`) and `coronal_signedLapMatrix_starGraph_canonical`
    (`LaplacianSpectrum.lean`).
  - Repaired star $Q$ and $L$ cubics and spectra: `starQLCubic`,
    `charpoly_signedSignlessLapMatrix_nbhdCorona_starGraph`,
    `matrixSpectrum_signedSignlessLapMatrix_nbhdCorona_starGraph`,
    `charpoly_signedLapMatrix_nbhdCorona_starGraph`, and
    `matrixSpectrum_signedLapMatrix_nbhdCorona_starGraph` (`LaplacianSpectrum.lean`).
  - Finite counterexamples: `lemma6_star_L_coronal_counterexample` and
    `prop4_prop6_star_QL_cubic_counterexample` (`Counterexamples.lean`).

## Source & Attribution

- **Title**: *On Spectrum of Neighbourhood Corona Product of Signed Graphs*
- **Author(s)**: Bishal Sonar, Satyam Guragain, Ravi Srivastava
- **Copyright**: Copyright © 2023 Bishal Sonar, Satyam Guragain, Ravi Srivastava (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2310.12814v1 (`arXiv:2310.12814v1`, submitted 2023-10-19); DOI: https://doi.org/10.1007/978-981-97-6798-4_7; Patel, M.K., Ashraf, M., Mahdou, N., Kim, H. (eds) *Algebra and Its Applications. ICAA 2023*. Springer Proceedings in Mathematics & Statistics, vol. 474.
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Source Notes

- **arXiv version & figure disclosure**: The formalized version is `arXiv:2310.12814v1` (submitted
  2023-10-19). Its staged source archive contains the single LaTeX file
  `main.tex` and omits the illustrative figure file `Corona.pdf`
  referenced in `\includegraphics{Corona.pdf}` (`main.tex:120`). All mathematical definitions,
  edge/triad tables, theorems, lemmas, propositions, corollaries, and the worked `C₃ * P₂` example
  are fully specified symbolically in `main.tex`. In the worked example (`main.tex:647–668`), the
  factor spectra `S(A(Γ₁)) = {-1^(2), 2}` and `S(A(Γ₂)) = {-1, 1}` together with `(1, 1)`
  co-regularity uniquely determine the all-positive signed cycle `(C₃, +, +1)` and all-positive
  path `(P₂, +, +1)` up to switching; `Examples.lean` formalizes the exact algebraic radical
  eigenvalues rather than four-decimal approximations.
- **Axioms**: Proved strictly under standard Lean axioms (`propext`, `Classical.choice`,
  `Quot.sound`).
- **Statement refinements**: Several spectral and balancedness statements in `arXiv:2310.12814v1`
  require explicit hypotheses (such as mark consistency `σ₁(u, v) = μ₁(u) μ₁(v)` on the first
  factor, regularity of left factors in `Q`- and `L`-cospectrality, and constant marking or
  co-regularity in the net-regular `A`-coronal) or algebraic sign/pole corrections (such as
  `-2n μ(v₁)` in the signed star `L`-coronal, `r₁ + r₂ ± k₂` for the shifted co-regular `Q`/`L`
  pole, and `n₂ r₁ = (n + 1) r₁` in the star `Q`/`L` cubics). Every discrepancy is documented in
  `## Formalization Notes` and certified by a finite counterexample in `Structure.lean`, `Examples.lean`, and
  `Counterexamples.lean`.

## Module Map

| Source section (`main.tex`) | Mathematical content | Lean module |
|:--- |:--- |:--- |
| Section 1 (`main.tex:61–103`) | Signed degrees, canonical marking, net/co-regularity, signed `A`/`Q`/`L` matrices, incidence identity `R(H) I_m R(H)ᵀ = Q(H)`, real spectrum multisets, `M`-cospectrality, block Schur complement (Lemma 1.1) | `PaperLib/Combinatorics/SpectralGraph/SignedSpectrum.lean`, `Basic.lean`, `Examples.lean` |
| Section 2 & Subsection 2.1 (`main.tex:104–182`) | Neighbourhood corona product `Γ₁ * Γ₂`, vertex degrees, Table 1 signed edge counts, Table 2 signed triad counts (`T₀`–`T₃`) and total triads, Harary balancedness characterization (Theorem 2.1) and `C₄ * K₂` / `⊥ * K₂` sharpness witnesses | `Basic.lean`, `Structure.lean`, `Examples.lean` |
| Subsection 2.2 & 2.2.1 (`main.tex:183–371`) | Signed `M`-coronals over `RatFunc F`, Kronecker off-diagonal block decomposition, Lemmas 2.2–2.3 (`A`-coronals), Theorem 2.4 (`A`-charpoly), Propositions 2.5–2.6 (co-regular & star `A`-spectra), Corollary 1 (`A`-cospectrality) | `PaperLib/Combinatorics/SpectralGraph/SignedSpectrum.lean`, `Basic.lean`, `AdjacencySpectrum.lean` |
| Subsection 2.2.2 (`main.tex:373–528`) | Lemmas 2.7–2.8 (`Q`-coronals), Theorem 2.9 (`Q`-charpoly), Propositions 2.10–2.11 (co-regular & star `Q`-spectra), Corollary 2 (`Q`-cospectrality) | `PaperLib/Combinatorics/SpectralGraph/SignedSpectrum.lean`, `LaplacianSpectrum.lean` |
| Subsection 2.2.3 (`main.tex:530–668`) | Lemmas 2.12–2.13 (`L`-coronals), Theorem 2.14 (`L`-charpoly), Propositions 2.15–2.16 (co-regular & star `L`-spectra), Corollary 3 (`L`-cospectrality), worked `C₃ * P₂` spectral example | `PaperLib/Combinatorics/SpectralGraph/SignedSpectrum.lean`, `LaplacianSpectrum.lean`, `Examples.lean` |
| Cross-cutting sharpness & counterexamples | Explicit finite counterexamples for mark consistency, left `Q`/`L` regularity, co-regular `Q`/`L` poles & multiplicities, star `L`-coronal sign, star `Q`/`L` cubics, and net-regular / non-canonical markings | `Counterexamples.lean` |
