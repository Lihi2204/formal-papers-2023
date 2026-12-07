# Formalization of *Almost paratopological groups* (`arXiv:2306.06241v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Almost paratopological groups*
- **Author(s)**: Evgenii Reznichenko
- **Copyright**: Copyright © 2023 Evgenii Reznichenko (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2306.06241 (`arXiv:2306.06241v2`, submitted 2023-06-09); arXiv math.GN (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

- **Namespace**: `Papers.arxiv_2306_06241`

## Module Layout

### Paper Modules (`Papers/arxiv_2306_06241/`)

- [`Papers/arxiv_2306_06241/Defs.lean`](Papers/arxiv_2306_06241/Defs.lean): Section 1–2 definitions (`HasCountableExtent`, `IsOmegaCellular`, `IsSigmaSpace`, `IsSigmaCountablyCompact`, `IsCloselySigmaCountablyCompact`, `IsMaltsevOp`, `IsSeparatelyContinuousMaltsevOp`, `groupMaltsevOp`) and Statement 1.
- [`Papers/arxiv_2306_06241/Rsa.lean`](Papers/arxiv_2306_06241/Rsa.lean): Section 3 (`IsTopologyPreserving`, Proposition 1, Theorems 1 and 2, Propositions 2 and 3, Theorems 3 and 4).
- [`Papers/arxiv_2306_06241/Apt.lean`](Papers/arxiv_2306_06241/Apt.lean): Section 4, part 1 (`IsAlmostParatopologicalGroup`, Theorem 5, Example 1, Propositions 4 and 5).
- [`Papers/arxiv_2306_06241/AptCompact.lean`](Papers/arxiv_2306_06241/AptCompact.lean): Section 4, part 2 (`symTopology`, `symTopology_le`, `SymGroup`, `continuous_symGroupMulEquiv`, Proposition 6, Proposition 7, Theorem 6, Corollary 1).
- [`Papers/arxiv_2306_06241/Maltcev.lean`](Papers/arxiv_2306_06241/Maltcev.lean): Section 5 (`HasPropertyUs`, `hasPropertyUs_of_countable_network`, Propositions 8 and 9, Theorem 7, Corollary 2).
- [`Papers/arxiv_2306_06241/Ccc.lean`](Papers/arxiv_2306_06241/Ccc.lean): Section 6 (Theorems 8–10 and Corollaries 3–4).
- [`Papers/arxiv_2306_06241/Examples.lean`](Papers/arxiv_2306_06241/Examples.lean): machine-checked non-$T_1$ counterexample (`counterexample_without_t1`), basis-generated $\tau_{\mathrm{Sym}}$ counterexample (`symBasis_not_closed_under_union`), and nontrivial intended-domain non-vacuity witnesses (`nonvacuity_compact_almostParatopological`, `nonvacuity_sigma_maltsev_group`, `nonvacuity_topologyPreserving_hom`).

### Supporting Reusable Library Modules (`PaperLib/`)

- [`PaperLib/Topology/Separation/HomogeneousSymmetry.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Topology/Separation/HomogeneousSymmetry.lean): topological homogeneity (`TopologicalSpace.IsHomogeneous`), homogeneity of semitopological groups, and Arkhangel'skiĭ's and Motorov's theorems (`IsHomogeneous.r0Space`, `IsHomogeneous.r0Space_of_compactSpace`).
- [`PaperLib/Topology/Algebra/EllisSemitopological.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Topology/Algebra/EllisSemitopological.lean): Ellis's theorem that every compact Hausdorff semitopological group is a topological group (`IsTopologicalGroup.of_compactSpace_t2_separatelyContinuousMul`), together with the compact Hausdorff paratopological and compact metric semitopological cases.

## Paper-to-Lean Fidelity Table

| # | Paper Ref | Source Location | Lean Declaration | Statement Status | Proof Status | Notes |
|---|---|---|---|---|---|---|
| 1 | Def. of Mal'tsev op | `intro.tex:18-28` | `IsMaltsevOp`, `IsSeparatelyContinuousMaltsevOp`, `groupMaltsevOp`, `isMaltsevOp_retract` | Exact | Proved | Ternary op with `M x y y = x`, `M x x y = y`, separate continuity, and retracts |
| 2 | Def. of $R_0$, extent, ccc, $\omega$-cellular | `defs.tex:19-29` | Mathlib `R0Space`, `SeparationQuotient`; PaperLib `TopologicalSpace.cellularity`; `HasCountableExtent`, `IsOmegaCellular` | Exact | Proved | Includes `IsOmegaCellular.cellularity_le_aleph0` and `IsOmegaCellular.of_continuous_surjective` |
| 3 | Def. of $\Sigma$-space, closely $\sigma$-countably compact | `defs.tex:32-35, 37, 51-54` (omits `defs.tex:36`) | `IsSigmaSpace`, `IsSigmaCountablyCompact`, `IsCloselySigmaCountablyCompact` | Clarified (omits `defs.tex:36`) | Proved | Includes `IsCloselySigmaCountablyCompact`, `IsLindelofSigma`, and `SigmaCompactSpace` implications and bridge from `TopologicalSpace.IsSigmaSpace`; false prose remark at `defs.tex:36` omitted (see `## Formalization Notes`) |
| 4 | Statement 1 | `defs.tex:39-48` | `isSigmaSpace_and_hasCountableExtent_iff_countable_network`, `isSigmaSpace_and_hasCountableExtent_of_countable_network` | Clarified (`[T1Space X]`) | Proved | Russian convention ($T_3$ = regular + $T_1$); converse unconditional, forward requires $T_1$ (see `## Formalization Notes` and `Examples.lean`) |
| 5 | Proposition 1 | `rsa.tex:8-22` | `IsTopologyPreserving`, `isTopologyPreserving_tfae` | Exact | Proved | 3-way TFAE characterization of topology-preserving maps |
| 6 | Theorem 1 (Arkhangel'skiĭ) | `rsa.tex:43-45` | `arkhangelskii_r0Space` | Exact | Proved | Every homogeneous space with compact singleton closures is $R_0$ |
| 7 | Theorem 2 (Motorov) | `rsa.tex:47-49` | `motorov_r0Space` | Exact | Proved | Every homogeneous compact space is $R_0$ |
| 8 | Proposition 2 | `rsa.tex:54-72` | `isOpenMap_and_separatelyContinuousMul_of_isQuotientMap_monoidHom` | Exact | Proved | Surjective quotient monoid homomorphisms from semitopological groups are open |
| 9 | Proposition 3 | `rsa.tex:76-86` | `isTopologyPreserving_monoidHom_iff`, `separatelyContinuousMul_of_isTopologyPreserving_monoidHom` | Exact | Proved | Characterizes topology-preserving surjective monoid homomorphisms |
| 10 | Theorem 3 | `rsa.tex:90-102` | `indiscreteKernelSubgroup`, `quotientIndiscreteKernelHomeomorphSeparationQuotient`, `quotient_indiscreteKernel_properties` | Exact | Proved | $H = \overline{\{1\}} \cap (\overline{\{1\}})^{-1}$ is normal indiscrete and $G/H \simeqₜ G_{T_0}$ |
| 11 | Theorem 4 | `rsa.tex:106-109` | `r0Space_and_quotient_closure_one_of_isCompact` | Exact | Proved | When $\overline{\{1\}}$ is compact in a semitopological group, $G$ is $R_0$ and $G/\overline{\{1\}}$ is $T_1$ |
| 12 | Def. of almost paratopological | `apt.tex:1-4` | `IsAlmostParatopologicalGroup`, `isAlmostParatopologicalGroup_iff` | Exact | Proved | $1 \notin \overline{\{g\}} \implies \exists U \in \mathcal{N}(1)$ open, $g \notin U^2$ |
| 13 | Theorem 5 | `apt.tex:6-20` | `IsAlmostParatopologicalGroup.subgroup`, `.pi`, `.of_continuousMul`, `.of_t2Space_continuousInv`, `.of_bijective_monoidHom` | Exact | Proved | All 5 preservation and implication clauses formalized |
| 14 | Example 1 | `apt.tex:33-35` | `CofiniteIntGroup`, `cofiniteIntGroup_compact_t1_quasitopological_not_almostParatopological` | Exact | Proved | $(\mathbb{Z}, \tau_{\mathrm{cof}})$ is compact $T_1$ quasitopological, not almost paratopological |
| 15 | Proposition 4 | `apt.tex:38-43` | `closure_eq_iInter_mul_inv_nhds`, `closure_eq_iInter_inv_mul_nhds` | Exact | Proved | $\overline{M} = \bigcap_{U \in \mathcal{N}(1)} M U^{-1} = \bigcap_{U \in \mathcal{N}(1)} U^{-1} M$ |
| 16 | Proposition 5 | `apt.tex:50-81` | `almostParatopologicalRadical_eq_iInter`, `isAlmostParatopologicalGroup_iff_radical_eq`, `closure_antidiagonalGroupSet`, `isAlmostParatopologicalGroup_and_t1Space_tfae` | Exact | Proved | Characterizes $E_G = \bigcap_{U \in \mathcal{N}(1)} \overline{U^{-1}}$ and $\overline{S_G}$ |
| 17 | Proposition 6 | `apt.tex:101-126` | `symTopology`, `symTopology_le`, `SymGroup`, `continuous_symGroupMulEquiv`, `symGroup_quasitopological`, `symGroup_isTopologicalGroup`, `symGroupHomeomorphAntidiagonal`, `symGroup_closedEmbedding_and_t2Space` | Clarified (basis-generated) | Proved | $\tau_{\mathrm{Sym}}$ generated by basis $\{U \cap V^{-1}\}$, finer than $\tau$, $\mathrm{Sym}(G) \simeqₜ S_G$, closed embedding into $G^2$ (see `## Formalization Notes`) |
| 18 | Proposition 7 | `apt.tex:158-161` | `isTopologyPreserving_separatelyContinuousMul_iff`, `_continuousInv_iff`, `_quasitopological_iff`, `_continuousMul_iff`, `_isAlmostParatopologicalGroup_iff`, `_compactSpace_iff` | Exact | Proved | Invariance of all 5 properties under topology-preserving homomorphisms |
| 19 | Theorem 6 | `apt.tex:164-166` | `IsTopologicalGroup.of_compactSpace_isAlmostParatopologicalGroup` | Exact | Proved | Every compact almost paratopological group is a topological group |
| 20 | Corollary 1 | `apt.tex:194-196` | `IsTopologicalGroup.of_compactSpace_continuousMul` | Exact | Proved | Ravsky's theorem: every compact paratopological group is a topological group |
| 21 | Proposition 8 | `maltcev.tex:16-18` | `IsSigmaSpace.hasPropertyUs`, `hasPropertyUs_of_countable_network` | Clarified (`[T1Space X]`) | Proved | Regular $T_1$ $\Sigma$-space with countable extent satisfies $\mathrm{(U_s)}$; countable-network version needs no $T_1$ (see `## Formalization Notes`) |
| 22 | Proposition 9 | `maltcev.tex:79-82` | `IsSeparatelyContinuousMaltsevOp.isOmegaCellular_of_hasPropertyUs` | Exact | Proved | Regular space with separately continuous Mal'tsev op and $\mathrm{(U_s)}$ is $\omega$-cellular (no $T_1$) |
| 23 | Theorem 7 | `maltcev.tex:186-189` | `IsSeparatelyContinuousMaltsevOp.isOmegaCellular_of_isSigmaSpace` | Clarified (`[T1Space X]`) | Proved | Regular $T_1$ $\Sigma$-space with countable extent and Mal'tsev op is $\omega$-cellular (see `## Formalization Notes`) |
| 24 | Corollary 2 | `maltcev.tex:191-194` | `IsSeparatelyContinuousMaltsevOp.isOmegaCellular_of_isCloselySigmaCountablyCompact`, `.isOmegaCellular_of_countablyCompactSpace` | Exact | Proved | Closely $\sigma$-countably compact and countably compact cases (proved for all `RegularSpace` without $T_1$) |
| 25 | Theorem 8 | `ccc.tex:3-6` | `IsOmegaCellular.of_quasitopologicalGroup_isSigmaSpace` | Clarified (`[T1Space G]`) | Proved | Regular $T_1$ quasitopological group that is $\Sigma$ with countable extent is $\omega$-cellular (see `## Formalization Notes`) |
| 26 | Corollary 3 | `ccc.tex:8-20` | `IsOmegaCellular.of_quasitopologicalGroup_isCloselySigmaCountablyCompact`, `.of_quasitopologicalGroup_isLindelofSigma`, `.of_quasitopologicalGroup_sigmaCompactSpace` | Exact | Proved | Closely $\sigma$-countably compact, Lindelöf $\Sigma$, and $\sigma$-compact cases (proved for all `RegularSpace` without $T_1$) |
| 27 | Theorem 9 | `ccc.tex:23-29` | `IsOmegaCellular.of_isAlmostParatopologicalGroup_prod` | Clarified (`[T1Space G]`) | Proved | Regular $T_1$ almost paratopological group with $G^2$ a $\Sigma$-space of countable extent (see `## Formalization Notes`) |
| 28 | Theorem 10 | `ccc.tex:34-37` | `IsOmegaCellular.of_isAlmostParatopologicalGroup_isLindelofSigma` | Exact | Proved | Regular Lindelöf $\Sigma$ almost paratopological group is $\omega$-cellular (proved for all `RegularSpace` without $T_1$) |
| 29 | Corollary 4 | `ccc.tex:39-51` | `IsOmegaCellular.of_isAlmostParatopologicalGroup_prod_isCloselySigmaCountablyCompact`, `.of_isAlmostParatopologicalGroup_isLindelofSigma`, `.of_isAlmostParatopologicalGroup_sigmaCompactSpace` | Exact | Proved | All three clauses for regular almost paratopological groups (proved for all `RegularSpace` without $T_1$) |
| 30 | Counterexamples & non-vacuity witnesses | `defs.tex:39-48`, `apt.tex:103`, `maltcev.tex:16-18, 186-189`, `ccc.tex:3-6, 23-29` | `CounterexampleRealPerm2Group`, `counterexample_without_t1`, `UpperIntGroup`, `symBasis_not_closed_under_union`, `nonvacuity_compact_almostParatopological`, `nonvacuity_sigma_maltsev_group`, `nonvacuity_topologyPreserving_hom` | Witness | Proved | Machine-checked counterexamples (`¬ T1Space`, non-union-closed `symBasis`) and nontrivial intended-domain witnesses (`Circle`, `ℝˣ`, projection hom) |

## Formalization Notes

### Implicit $T_1$ Separation in Russian General Topology Conventions (`arXiv:2306.06241v2`)

In Russian general topology (following Arkhangel'skiĭ and Engelking), a *regular* space is assumed to be $T_1$ (i.e., $T_3$), whereas Mathlib's `RegularSpace` does not imply `T1Space`. Statement 1 (`defs.tex:39-48`) does not assume regularity in the source text, yet its proof selects points from a $\sigma$-locally finite (referred to in `defs.tex:45` as $\sigma$-discrete) family to form a closed discrete subset, which likewise requires $T_1$.

- **Statements requiring `[T1Space]`**:
  - Statement 1 (`defs.tex:39-48`, `arXiv:2306.06241v2`) — forward direction of `Papers.arxiv_2306_06241.isSigmaSpace_and_hasCountableExtent_iff_countable_network` (the converse `isSigmaSpace_and_hasCountableExtent_of_countable_network` holds without `[T1Space]`);
  - Proposition 8 (`maltcev.tex:16-18`, `arXiv:2306.06241v2`) — `Papers.arxiv_2306_06241.IsSigmaSpace.hasPropertyUs`;
  - Theorem 7 (`maltcev.tex:186-189`, `arXiv:2306.06241v2`) — `Papers.arxiv_2306_06241.IsSeparatelyContinuousMaltsevOp.isOmegaCellular_of_isSigmaSpace`;
  - Theorem 8 (`ccc.tex:3-6`, `arXiv:2306.06241v2`) — `Papers.arxiv_2306_06241.IsOmegaCellular.of_quasitopologicalGroup_isSigmaSpace`;
  - Theorem 9 (`ccc.tex:23-29`, `arXiv:2306.06241v2`) — `Papers.arxiv_2306_06241.IsOmegaCellular.of_isAlmostParatopologicalGroup_prod`.
- **Machine-checked counterexample without $T_1$**: `Papers.arxiv_2306_06241.counterexample_without_t1` (`Examples.lean`, proved under standard Lean axioms) constructs the product topological group `CounterexampleRealPerm2Group` = $(\mathbb{R}, +, \bot) \times (S_2, \top)$ of the uncountable discrete real group with the two-element indiscrete group. It is a regular non-$T_1$ topological group (hence quasitopological, almost paratopological, and equipped with a separately continuous Mal'tsev operation) such that both $G$ and $G \times G$ are $\Sigma$-spaces with countable extent (its only closed discrete subset is $\emptyset$), yet $G$ admits no countable network modulo closed countably compact sets, fails property $\mathrm{(U_s)}$, and is not $\omega$-cellular.
- **Statements holding for all `RegularSpace` without `[T1Space]`**: by working directly from a countable network modulo closed countably compact sets (`hasPropertyUs_of_countable_network`) and passing to the $T_1$ quotient $G / H$ via topology-preserving homomorphisms (`quotient_indiscreteKernel_properties`, `IsTopologyPreserving.isOmegaCellular_iff`), the formalization proves Corollary 2, Corollary 3, Theorem 10, and Corollary 4 (as well as Proposition 9) for arbitrary `RegularSpace` without requiring `[T1Space]`.

### Basis-Generated Symmetrized Topology (`apt.tex:101-106`, `arXiv:2306.06241v2`)

The source text (`apt.tex:103`) defines $\tau_{\mathrm{Sym}} = \{U \cap V^{-1} : U, V \in \tau\}$ and observes (`apt.tex:105`) that $\tau_{\mathrm{Sym}}$ is a topology stronger than $\tau$. Literally, the family $\mathcal{B} = \{U \cap V^{-1} : U, V \in \tau\}$ contains $\varnothing$ and $G$ and is closed under finite intersections, so it forms a topological basis, but it need not be closed under unions—even for a $T_0$ paratopological group.

- **Machine-checked counterexample**: `Papers.arxiv_2306_06241.symBasis_not_closed_under_union` (`Examples.lean`, proved under standard Lean axioms) equips the additive group $\mathbb{Z}$ with the upper-set topology $\tau_{\mathrm{upper}}$ generated by $\{x \in \mathbb{Z} : k \le x\}$ (`UpperIntGroup`), verifies that it is a $T_0$ paratopological group (`upperIntGroup_paratopological_t0_not_topological`), and shows that $\{0\}, \{2\} \in \mathcal{B}$ while $\{0\} \cup \{2\} \notin \mathcal{B}$.
- **Formalization**: `Papers.arxiv_2306_06241.symTopology` (`AptCompact.lean`) defines $\tau_{\mathrm{Sym}}$ as `TopologicalSpace.generateFrom` of the basis $\mathcal{B}$, which is finer than $\tau$ (`symTopology_le`, `continuous_symGroupMulEquiv`) and validates Proposition 6, Theorem 6, Theorem 9, and Corollary 4 in full generality.

### $\sigma$-Countably Compact vs. Closely $\sigma$-Countably Compact Spaces (`defs.tex:36, 51-54`, `arXiv:2306.06241v2`)

In Section 2, the unnumbered prose remark at `defs.tex:36` states that "$\sigma$-countably compact spaces are $\Sigma$-spaces." Without requiring the countably compact pieces to be closed, this claim does not hold in general: $\mathbb{N}$ equipped with the initial-segment topology generated by $\{\{k \in \mathbb{N} \mid k < n\} : n \in \mathbb{N}\}$ is a $T_0$ $\sigma$-countably compact space (as the countable union of the finite, hence countably compact, initial segments $\{k \in \mathbb{N} \mid k < n\}$), yet every nonempty closed subset is a cofinite tail $\{k \in \mathbb{N} \mid k \ge m\}$, which fails countable compactness, so no cover by closed countably compact sets exists and the space is not a $\Sigma$-space.

The source paper itself supersedes this prose remark at `defs.tex:53-54` by defining *closely* $\sigma$-countably compact spaces—countable unions of *closed* countably compact subspaces—and stating that every closely $\sigma$-countably compact space is a $\Sigma$-space with countable extent, and likewise treats $\sigma$-countably compact groups as open in Question 1(1) (`ccc.tex:58-59`). Accordingly, `Defs.lean` defines both `IsSigmaCountablyCompact` (`defs.tex:51`) and `IsCloselySigmaCountablyCompact` (`defs.tex:53`), omits the unnumbered remark at `defs.tex:36`, and proves `IsCloselySigmaCountablyCompact.isSigmaSpace_and_hasCountableExtent` (`defs.tex:54`).

## Open Questions Noted in the Paper

- **Question 1** (`ccc.tex:54-71`): for a semitopological group $G$, asks which of the following six conditions imply that $G$ is an $\omega$-cellular space (or ccc):
  1. $G$ is a $\sigma$-countably compact (optionally regular) almost paratopological, paratopological, or quasitopological group;
  2. $G$ is a closely $\sigma$-countably compact regular almost paratopological or paratopological group;
  3. $G$ is a (closely $\sigma$-)countably compact almost paratopological, paratopological, or quasitopological group (without assuming regularity);
  4. $G$ is a $\sigma$-compact almost paratopological, paratopological, or quasitopological group (without assuming regularity);
  5. $G$ is a Lindelöf $\Sigma$ semitopological group;
  6. $G$ is a $\sigma$-compact regular semitopological group.

  These are open problems posed at the end of Section 6 and are not asserted as theorems in the source.
