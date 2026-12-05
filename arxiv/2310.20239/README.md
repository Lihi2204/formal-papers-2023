# Coded Caching Schemes for Multiaccess Topologies via Combinatorial Design (`arXiv:2310.20239`)

## Formalization Notes

The notes below record boundary discrepancies identified in the compiled LaTeX source
`GMACC-10-10.tex` of Minquan Cheng, Kai Wan, Petros Elia, and
Giuseppe Caire, *"Coded Caching Schemes for Multiaccess Topologies via Combinatorial Design"*
(`arXiv:2310.20239v1`, `arXiv:2310.20239`, DOI: `https://doi.org/10.1109/tit.2025.3567008`),
together with their formalized counterexamples and amended statements in
`namespace Papers.arxiv_2310_20239`.

### 1. Theorem 1, Eq. (13) (lines 872–883): Zero-Memory Endpoint $\mu = 0$

- **Compiled statement**: Theorem 1 states that for a $t$-$(\Gamma, L, 1)$ design $(\mathcal{X}, \mathfrak{B})$ with $K = \binom{\Gamma}{t}/\binom{L}{t}$ users and any $\mu \in \{0, \frac{1}{\Gamma}, \frac{2}{\Gamma}, \ldots, \frac{\Gamma - L}{\Gamma}\}$, the lower convex envelope of the memory-load points $(M, R_{\text{Th1}}) = (\mu N, R_{\text{Th1}}(\mu))$ defined by Eq. (13) is achievable, where
  $$R_{\text{Th1}}(\mu) = \frac{\binom{\Gamma}{t + \mu\Gamma} - K\binom{L}{t + \mu\Gamma} - \sum_{i=1}^{\mu\Gamma - 1} \binom{L}{t+i}\binom{\Gamma - L}{\mu\Gamma - i}}{\binom{\Gamma}{\mu\Gamma}\binom{L}{t}}.$$
- **Discrepancy at $\mu = 0$**: Evaluating Eq. (13) at $\mu = 0$ ($\mu\Gamma = 0$) gives an empty sum $\sum_{i=1}^{-1} (\cdots) = 0$ and numerator $\binom{\Gamma}{t} - K\binom{L}{t} = \binom{\Gamma}{t} - \frac{\binom{\Gamma}{t}}{\binom{L}{t}}\binom{L}{t} = 0$, yielding $(M, R_{\text{Th1}}(0)) = (0, 0)$. In any multiaccess coded caching system with $K \ge 1$ users, $N \ge 1$ files, and zero cache capacity at every cache-node ($M = 0$), zero-error recovery of an arbitrary requested file requires worst-case normalized broadcast load at least $1$, so $(M, R) = (0, 0)$ is not achievable (and the Section V scheme itself requires $1 \le \mu\Gamma \le \Gamma - L$).
- **Counterexamples**:
  - `Papers.arxiv_2310_20239.not_isMACCAchievable_zero_zero` (`TDesignScheme.lean`) proves `¬ IsMACCAchievable L K Γ N B 0 0` for every multiaccess topology `B`, and `not_isMACCAchievable_unrepaired_tDesign_convexHull` refutes achievability of the un-repaired convex hull across `g ∈ {0, ..., Γ - L}` for every `t-(Γ, L, 1)` design.
  - `Papers.arxiv_2310_20239.not_isMACCAchievable_unrepaired_completeTwoFour` (`TDesignScheme.lean`, on the complete `2-(4, 2, 1)` design with `N = 6`) and `Papers.arxiv_2310_20239.not_isMACCAchievable_unrepaired_fano_convexHull` (`TDesignLambdaScheme.lean`, on the Fano `2-(7, 3, 1)` design of Sketch 1 with `N = 7`) instantiate closed genuine-carrier counterexamples satisfying all standing assumptions of Theorem 1.
- **Amended statements**:
  - `Papers.arxiv_2310_20239.theorem_tDesign_macc_point` (`TDesignScheme.lean`) proves exact achievability of `((g / Γ) * N, tDesignLoad Γ L t #B_set g)` for every `1 ≤ g ≤ Γ - L`.
  - `Papers.arxiv_2310_20239.theorem_tDesign_macc_convexHull` (`TDesignScheme.lean`) proves achievability of the lower convex envelope after replacing the `g = 0` anchor with the zero-memory uncoded point `(0, min K N)` (`tDesignMACCAnchor`).

### 2. Lemma 2 (lines 314–318): Full-Memory Endpoint $\mu = K / K = 1$ in the MN PDA

- **Compiled statement**: Lemma 2 states that for any positive integer $K$ and any $\mu \in \{\frac{1}{K}, \frac{2}{K}, \ldots, \frac{K}{K}\}$, there exists a $(K, \binom{K}{K\mu}, \binom{K-1}{K\mu - 1}, \binom{K}{K\mu + 1})$ Placement Delivery Array (PDA), giving a $(K, M, N)$ shared-link coded caching scheme with $M/N = \mu$ and $R = K(1 - \mu)/(K\mu + 1)$.
- **Discrepancy at $\mu = 1$**: By Definition 1 (line 255), a $(K, F, Z, S)$ PDA requires $S \in \mathbb{Z}^+$ ($S > 0$, since message entries come from $[S] = \{1, \ldots, S\}$ and each integer in $[S]$ appears at least once). At the boundary index $\mu = K/K = 1$ ($K\mu = K$), the fourth parameter equals $S = \binom{K}{K + 1} = 0$, so no such PDA exists.
- **Counterexample**: `Papers.arxiv_2310_20239.not_exists_isPDA_mn_at_mu_eq_one` (`Defs.lean`) proves that for every $K$, no $(K, \binom{K}{K}, \binom{K-1}{K-1}, \binom{K}{K+1})$ PDA exists.
- **Amended statements**:
  - `Papers.arxiv_2310_20239.exists_mn_isPDA` (`Defs.lean`) constructs the Maddah-Ali--Niesen $(K, \binom{K}{t}, \binom{K-1}{t-1}, \binom{K}{t+1})$ PDA for all $1 \le t < K$.
  - `Papers.arxiv_2310_20239.mn_sharedLink_achievable` (`Defs.lean`) proves that the shared-link memory-load tradeoff $((t/K)N, (K - t)/(t + 1))$ holds for all $1 \le t \le K$ (combining `exists_mn_sharedLinkScheme` for $1 \le t < K$ with the full-memory zero-load scheme `trivialFullMemSharedLinkScheme` at $t = K$).

### 3. Section IV.A Comparison with Muralidhar--Rajan (lines 960–961): Equality at $(m, t) = (2, 1)$

- **Compiled statement**: Following Lemma 7, lines 960–961 compare the Theorem 2 scheme (at $L = t$, $s = m - 1$, load $R_{\text{Th2}} = (q - 1)^t$) with the Muralidhar--Rajan cross-resolvable scheme (load $R_{\text{MR}} = \binom{m}{t}(\frac{q - 1}{2})^t$), stating that $R_{\text{Th2}} / R_{\text{MR}} = 2^t / \binom{m}{t} < 1$ always holds when $t \le m / 2$.
- **Discrepancy at $(m, t) = (2, 1)$**: For $m = 2$ and $t = 1$, one has $t = 1 \le 2/2 = m/2$, while $2^1 / \binom{2}{1} = 2 / 2 = 1$ and $R_{\text{Th2}} = q - 1 = 2 \cdot \frac{q - 1}{2} = R_{\text{MR}}$, so the inequality is an equality rather than a strict inequality at $(m, t) = (2, 1)$.
- **Counterexample**: `Papers.arxiv_2310_20239.not_two_pow_lt_choose_two_one` and `Papers.arxiv_2310_20239.not_load_tGDD_lt_load_mr_two_one` (`CrossResolvableScheme.lean`) refute strict load improvement at $(m, t) = (2, 1)$ for every $q$.
- **Amended statements**:
  - `Papers.arxiv_2310_20239.load_tGDD_le_load_mr` (`CrossResolvableScheme.lean`) proves the non-strict inequality $R_{\text{Th2}} \le R_{\text{MR}}$ ($2^t / \binom{m}{t} \le 1$) for all $1 \le t$, $2t \le m$, and $q \ge 2$.
  - `Papers.arxiv_2310_20239.load_tGDD_lt_load_mr` (`CrossResolvableScheme.lean`) proves the sharp strict inequality $R_{\text{Th2}} < R_{\text{MR}}$ ($2^t / \binom{m}{t} < 1$) for all $m \ge 3$, $1 \le t$, $2t \le m$, and $q \ge 2$ (while `subpacketization_tGDD_lt_mr` holds for all $m \ge 1$ and $q \ge 2$).

### 4. Section IV.B `2-(m, q, 3, 1)` GDD PDA Parameter $S$ (line 1067)

- **Compiled statement**: In the specialization of Corollary 2 to a $2$-$(m, q, 3, 1)$ GDD paired with $\mathrm{OA}(m, q, m)$, line 1067 states that the resulting user-delivery array has $S = (q - 1)^2 q^m$ distinct multicast messages.
- **Discrepancy at $m = 3$ ($L = 3 > t = 2$)**: Under the Case 3 ($s = m$) construction with $L = 3 > t = 2$, Corollary 2 guarantees only the upper bound $S \le (q - 1)^t q^m$ (`GMACC-10-10.tex`, line 993). When $m = 3$, every block hits all $m = 3$ groups, so for any vector $\mathbf{e} \in [q]^3$ matching a fixed block $b_0$ across all three coordinates, no row can enter column fiber `colFiber hB A b e` and the label count satisfies $S < (q - 1)^2 q^3$ strictly.
- **Counterexamples**: `Papers.arxiv_2310_20239.strict_lt_S_two_three_three_one` (`GroupDivisibleScheme.lean`, for any `2-(3, q, 3, 1)` GDD and `OA_1(3, q, s)`) and the closed witness `Papers.arxiv_2310_20239.example3GDD_strict_lt_S` (using the dual of Example 4 with `fullCartesianOA (Fin 3) (Fin 2)`, giving $S < 8$) prove strict inequality $S < (q - 1)^2 q^3$.
- **Formalized statement**: `Papers.arxiv_2310_20239.corollary_tGDD_two_three_one_isPDA` (`GroupDivisibleScheme.lean`) proves existence of the $(m(m - 1)q^2/6,\, 3q^m,\, 3q^{m-3}(q^3 - (q - 1)^3),\, S)$ PDA with $0 < S \le (q - 1)^2 q^m$ and shared-link achievability at $(N - (q - 1)^3 N / q^3, (q - 1)^2 / 3)$.

### 5. Section VII, Eq. (46) (lines 1921–1930): Redundant Subsets When $\lambda > 1$ and $g \ge 2$

- **Compiled statement**: For a general $t$-$(\Gamma, L, \lambda)$ design ($\lambda > 1$) and $\mu\Gamma = g \in \{1, \ldots, \Gamma - L\}$, Section VII claims that all $S' = \sum_{i=1}^{g-1} \binom{L}{t+i}\binom{\Gamma - L}{g - i}$ subsets $\mathcal{S}$ of size $t + g$ satisfying $t + 1 \le \lvert \mathcal{S} \cap \mathcal{B} \rvert < t + g$ occur $\lambda$ times among the valid multicast pairs and can be eliminated via MDS coding, yielding the normalized load
  $$R = \frac{\lambda \binom{\Gamma}{t+g} - \lambda \sum_{i=1}^{g-1}\binom{L}{t+i}\binom{\Gamma-L}{g-i} - K \binom{L}{t+g}}{\binom{L}{t}\binom{\Gamma}{g}}.$$
- **Discrepancy for $\lambda > 1$, $g \ge 2$, and $L \ge t + g$ with $\lvert \mathcal{B}_1 \cap \mathcal{B}_2 \rvert > t$**: For $g = 1$ ($\mu\Gamma = 1$), the sum over $1 \le i \le g - 1$ is empty ($S' = 0$) and Eq. (46) holds unconditionally. When $g \ge 2$, $L \ge t + g$, and two distinct blocks $\mathcal{B}, \mathcal{B}' \in \mathfrak{B}$ intersect in $\ge t + 1$ points (possible when $\lambda > 1$), a $(t + g)$-subset $\mathcal{S} \not\subseteq \mathcal{B}$ with $t + 1 \le \lvert \mathcal{S} \cap \mathcal{B} \rvert < t + g$ can still satisfy $\mathcal{S} \subseteq \mathcal{B}'$, so its top occurrence rank is already excluded from the PDA labels and Eq. (46) subtracts it twice. On the simple $2$-$(10, 7, 56)$ design `completeTwoTenSevenBlocks` ($\lambda = 56 > 1$, $K = 120$) at $g = 3 \le 10 - 7$, Eq. (46) evaluates to $-1/15 < 0$, which is unachievable for any $N \ge 1$.
- **Counterexamples**: `Papers.arxiv_2310_20239.tDesignLambdaLoad_completeTwoTenSeven_neg` and `Papers.arxiv_2310_20239.not_isMACCAchievable_unrepaired_lambda_eq46` (`TDesignLambdaScheme.lean`) prove `tDesignLambdaLoad 10 7 2 56 #completeTwoTenSevenBlocks 3 = -1 / 15 < 0` and refute MACC achievability for every $N$.
- **Formalized statement**: `Papers.arxiv_2310_20239.tDesignLambda_macc_mds_achievable` (`TDesignLambdaScheme.lean`) establishes exact MACC achievability of Eq. (46)'s load under the complete condition `g = 1 ∨ L < t + g ∨ ∀ B₁ ∈ B_set, ∀ B₂ ∈ B_set, B₁ ≠ B₂ → #(B₁ ∩ B₂) ≤ t` (discharged at $g = 1$ for the $2$-$(7, 4, 2)$ biplane in `fanoCompl_macc_achievable`).

### Convention Note: Lemma 3 (lines 549–555; cf. Remark 2, line 1935)

In Lemma 3, asymptotic existence of $t$-$(\Gamma, L, \lambda)$ designs for all $1 \le t \le L$ and $\lambda > 0$ holds unconditionally for indexed block families permitting repeated blocks (`IsIndexedTDesign`, formalized in `Papers.arxiv_2310_20239.lemma_keevash_indexed_design_existence` in `CombinatorialDesigns.lean`), whereas restricting to simple block sets (`Finset (Finset X)`) requires the simplicity condition $t < L \lor \lambda = 1$ (`lemma_keevash_design_existence`, with the simple $t = L, \lambda \ge 2$ counterexample `lemma_keevash_simple_same_disproof`).

## Source & Attribution

- **Title**: *Coded Caching Schemes for Multiaccess Topologies via Combinatorial Design*
- **Author(s)**: Minquan Cheng, Kai Wan, Petros Elia, Giuseppe Caire
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2310.20239 (`arXiv:2310.20239v1`, `arXiv:2310.20239`); DOI: https://doi.org/10.1109/tit.2025.3567008; IEEE Transactions on Information Theory
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory formalizes Minquan Cheng, Kai Wan, Petros Elia, and Giuseppe Caire, *"Coded Caching Schemes for Multiaccess Topologies via Combinatorial Design"* (`arXiv:2310.20239v1`, `GMACC-10-10.tex`) in Lean 4 inside `namespace Papers.arxiv_2310_20239`.

The paper constructs coded caching schemes for multiaccess coded caching (MACC) networks—where $K$ cacheless users each access $L$ out of $\Gamma$ cache-nodes—whose user-to-cache connectivity is governed by $t$-designs ($t$-$(\Gamma, L, \lambda)$ designs) and $t$-group divisible designs ($t$-$(m, q, L, 1)$ GDDs) paired with orthogonal arrays $\mathrm{OA}_\lambda(m, q, s)$, and extends both constructions to Placement Delivery Arrays (PDAs) for the Maddah-Ali--Niesen shared-link model.

## Module Architecture

| Module | Contents & Compiled Source Correspondence |
|:--- |:--- |
| `Papers/arxiv_2310_20239.lean` | Top-level umbrella re-exporting all modules of `Papers.arxiv_2310_20239`. |
| `Papers/arxiv_2310_20239/Defs.lean` | Section II.A shared-link coded caching scheme carrier (`SharedLinkScheme`), PDA definition (`PDAEntry`, `IsPDA`, `compressPDA`), Algorithm 1 & Lemma 1 (`pdaSharedLinkScheme`, `IsExactSharedLinkAchievable.of_isPDA`), Lemma 2 Maddah-Ali--Niesen PDA & tradeoff (`exists_mn_isPDA`, `mn_sharedLink_achievable`, boundary disproof `not_exists_isPDA_mn_at_mu_eq_one`), and Example 1 (`example1PDA`, `example1Scheme`, Table I). |
| `Papers/arxiv_2310_20239/MultiaccessModel.lean` | Section II.B multiaccess coded caching carrier (`MACCScheme`), Definition 2 three-array construction (`NodePlacementArray`, `UserRetrieveArray`, `maccSchemeOfThreeArrays`), Section V.D Vandermonde MDS multicast compression (`maccSchemeOfMDSCompression`), rational memory-sharing combinations (`MACCScheme.finComb`, `MACCScheme.ratConvexComb`), lower-convex-envelope achievability (`isMACCAchievable_of_mem_convexHull`), and zero-memory uncoded scheme (`trivialZeroMemMACCScheme`). |
| `Papers/arxiv_2310_20239/CombinatorialDesigns.lean` | Section III & Appendices A–B: `t`-design counting identities (Eqs. (4)–(5)), Lemma 3 Keevash / Glock--Kühn--Lo--Osthus asymptotic existence (`lemma_keevash_design_existence`, `lemma_keevash_indexed_design_existence`), `t`-GDD counting & Remark 1 (`tGDD_card_blocks_eq`, `tGDD_blocks_le_tDesign_blocks`, `exists_isTGDD_iff_fin_prod`), Example 3 (`example3GDD`), Lemma 4 Mohácsy / Chowla--Erdős--Straus / Keevash asymptotic `t`-GDD existence (`lemma_mohacsy_gdd_existence`), Definition 6 / Example 4 / Lemma 5 / Appendix A cross-resolvable duality (`lemma_crossResolvable_dual_isTGDD`), and Definition 7 / Examples 5–6 / Lemma 6 / Appendix B cross-resolvable--OA bijection (`crossResolvableEquivOA`). |
| `Papers/arxiv_2310_20239/CrossResolvableScheme.lean` | Section IV.A Lemma 7 Muralidhar--Rajan cross-resolvable MACC scheme generated by $\mathrm{OA}(m, q, m)$ (`mrPDA`, `isPDA_mrPDA`, `mrMACCScheme`, `lemma_mr_scheme_achievable`) and load/subpacketization comparisons against Theorem 2 (`not_load_tGDD_lt_load_mr_two_one`, `load_tGDD_le_load_mr`, `load_tGDD_lt_load_mr`, `subpacketization_tGDD_lt_mr`). |
| `Papers/arxiv_2310_20239/TDesignArrays.lean` | Section V.A–D three-array construction for $t$-$(\Gamma, L, 1)$ designs (`tDesignNodePlacement`, `tDesignUserRetrieve`, `tDesignCandidatePDA`), PDA compression (`tDesign_isPDA_compressPDA`), and Proposition 1 multicast message redundancy (`proposition_one`, `tDesignLoad`). |
| `Papers/arxiv_2310_20239/TDesignScheme.lean` | Section V.D MDS MACC scheme (`tDesignMDSMACCScheme`), zero-memory disproof (`not_isMACCAchievable_zero_zero`, `not_isMACCAchievable_unrepaired_completeTwoFour`), Theorem 1 Eq. (13) (`theorem_tDesign_macc_point`, `theorem_tDesign_macc_convexHull`), Section IV.A combinatorial specialization (`tDesign_macc_covers_combinatorial`), and Section IV.B Corollary 1 Eq. (16) + MN / combinatorial / Steiner triple system Eq. (18) specializations (`corollary_design_exists_isPDA`, `corollary_design_sharedLink_achievable`, `corollary_design_covers_MN`, `corollary_design_covers_combinatorial`, `corollary_design_sts_sharedLink`, `corollary_design_sts_sharedLink_displayed`). |
| `Papers/arxiv_2310_20239/TDesignLambdaScheme.lean` | Section VII general $\lambda \ge 1$ $t$-$(\Gamma, L, \lambda)$ design arrays and MDS MACC scheme (`tDesignLambdaCandidatePDA`, `proposition_one_lambda`, `tDesignLambda_macc_mds_achievable`), Eq. (46) counterexample (`completeTwoTenSevenBlocks`, `not_isMACCAchievable_unrepaired_lambda_eq46`), Remark 2 user-grouping comparison (`replicated_tDesign_macc_achievable`), Section IV.C Sketch 1 Fano $2$-$(7, 3, 1)$ scheme (`fanoBlocks`, `fano_sketch1_exists_isPDA`, `fano_sketch1_sharedLink_achievable`, `fano_sketch1_codedGain_eq`, `fano_sketch1_macc_achievable`), affine plane $\mathrm{AG}(2, 3)$ (`ag23Blocks`), and $2$-$(7, 4, 2)$ biplane (`fanoComplBlocks`, `fanoCompl_exists_isPDA`, `fanoCompl_sharedLink_achievable`, `fanoCompl_macc_achievable`). |
| `Papers/arxiv_2310_20239/GroupDivisibleArrays.lean` | Section VI three-array construction for $t$-$(m, q, L, 1)$ GDDs paired with $\mathrm{OA}_1(m, q, s)$ (`tGDDNodePlacement`, `tGDDUserRetrieve`, `tGDDCandidatePDA`), C3 verification (`tGDDCandidatePDA_c3`), PDA compression (`tGDD_isPDA_compressPDA`), and exact label-counting fibers (`sup_colFiber_eq_sup_oaAgreeExact`). |
| `Papers/arxiv_2310_20239/GroupDivisibleScheme.lean` | Theorem 2 Eq. (14) MACC scheme (`theorem_tGDD_macc_scheme`, `theorem_tGDD_macc_eq17`), Section IV.B Corollary 2 Eq. (17) shared-link PDA and exact broadcast counts across Cases 1–3 (`corollary_tGDD_exists_isPDA`, `corollary_tGDD_case1_exact_S`, `corollary_tGDD_case2_exact_S`, `corollary_tGDD_case3_exact_S_of_L_eq_t`), $2$-$(m, q, 3, 1)$ specialization (`corollary_tGDD_two_three_one_isPDA`), and Section IV.D Sketch 2 $2$-$(3, 2, 2, 1)$ MACC scheme (`sketch2_isPDA`, `sketch2_macc_realizes`). |

Reusable paper-independent definitions and theorems for orthogonal arrays, $t$-group divisible designs, cross-resolvable designs, and asymptotic design/GDD existence live in `PaperLib/Combinatorics/BlockDesign/OrthogonalArray.lean` and `PaperLib/Combinatorics/BlockDesign/DesignExistence.lean` (building on `PaperLib/Combinatorics/BlockDesign/TDesign.lean` and `PaperLib/Combinatorics/BlockDesign/SteinerTripleExistence.lean`).

## Scope

- **Compiled figures and comparison tables**: Fig. 1 (`multi-access`) illustrates the multiaccess coded caching system model (`MACCScheme`), Fig. 2 (`Relationship-PDA.pdf`) depicts the PDA specialization hierarchy (formalized in full across Corollaries 1–2 via `corollary_design_covers_MN`, `corollary_design_covers_combinatorial`, `corollary_tGDD_case1_t_eq_one`, `corollary_tGDD_case1_exact_S`, `corollary_tGDD_case2_exact_S`, and `corollary_tGDD_case3_exact_S_of_L_eq_t`), Table I gives the Example 1 delivery array (`example1Scheme`), and Figs. 3–4 (`design_R.pdf`, `design_F.pdf`) together with literature-survey / numerical comparison entries in Tables II–III are illustrative numerical benchmarks and survey summaries (while the algebraic formulas for the `2-(Γ, 3, 1)` STS and `2-(m, q, 3, 1)` GDD specializations in Eq. (18) and Section IV.B are proved in full).
- **Documented boundary repairs**: Five boundary/statement discrepancies in the compiled source ($\mu = 0$ in Theorem 1 Eq. (13), $\mu = 1$ in Lemma 2, $(m, t) = (2, 1)$ equality in Section IV.A, `S = (q - 1)^2 q^m` in Section IV.B's `2-(m, q, 3, 1)` GDD specialization, and the block-intersection / `g = 1` condition for Section VII Eq. (46)) are documented with compiling genuine-carrier counterexamples and amended theorems in `## Formalization Notes`.
