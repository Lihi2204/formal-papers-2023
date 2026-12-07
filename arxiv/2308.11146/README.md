# Finding Small Complete Subgraphs Efficiently

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 (`v4.36.0`) formalization of *Finding Small Complete Subgraphs Efficiently* by Adrian Dumitrescu and Andrzej Lingas (`arXiv:2308.11146`, bundled source dated February 11, 2024). All results are verified unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero megatheorem axioms.

## Source & Attribution

- **Title**: *Finding Small Complete Subgraphs Efficiently*
- **Author(s)**: Adrian Dumitrescu, Andrzej Lingas
- **Copyright**: Copyright © 2023 Adrian Dumitrescu, Andrzej Lingas (retained under CC BY 4.0; initial arXiv submission 2023, bundled `main.tex` dated February 11, 2024).
- **Source**: https://arxiv.org/abs/2308.11146 (`arXiv:2308.11146`, bundled `main.tex` dated February 11, 2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Libraries Reused

- **`Mathlib`**: `SimpleGraph`, `SimpleGraph.cliqueFinset`, `SimpleGraph.IsAcyclic`, `SimpleGraph.edgeFinset`, `Matrix`, `Real.rpow`, `Polynomial`, and finite combinatorics.
- **`Cslib`**: `Cslib.Algorithms.Lean.TimeM` for executable time-complexity instrumentation of `hybridListTrianglesM`, `degeneracyListCliquesM`, and `extensionCountCliquesM`.
- **`CslibFrontier`**:
  - `CslibFrontier.Combinatorics.SimpleGraph.Degeneracy` (`SimpleGraph.degeneracy`, `SimpleGraph.IsSubgraphDegenerate`, degeneracy orientations).
  - `CslibFrontier.Computability.Circuit.Arithmetic.MatrixMultiplication` (`ComputesMatMul`, `AdmissibleExponent`, `omega`, `two_le_omega`, `omega_le_nine_quarters`, bilinear tensors `mm`, `rank`, `IsRestriction`, `IsDegen`, `StrassenRank`, `AsymptoticRank`).

## Module Structure

| Module | Contents |
|---|---|
| `Papers/arxiv_2308_11146/Defs.lean` | Arboricity, Nash–Williams forest covering (Theorem 1), degeneracy bounds, acyclic orientations, `K_n`, `K_{a,b}`, `edgeMinDegSum` |
| `Papers/arxiv_2308_11146/HybridTriangles.lean` | `HybridGraphRep`, `hybridListTrianglesM`, `hybridListTrianglesFullM`, Chiba–Nishizeki `F(G) ≤ 2mα`, Lemma 1 (`F(G) ≤ 4 m^{3/2}`), Corollary 1, `degeneracyListCliquesM`, `degeneracyListCliquesFullM` |
| `Papers/arxiv_2308_11146/Constructions.lean` | Lemma 2 (`Θ(m^{3/2})` triangles), Lemma 3 (`arboricityCliqueGraph`, `Ω((2b)^{ℓ-2} m)` `K_ℓ`-cliques, small-arboricity obstruction), Figure 1 witness |
| `Papers/arxiv_2308_11146/RectMatMul.lean` | Rectangular arithmetic circuits `ComputesRectMatMul`, `RectAdmissibleExponent`, `rectOmega`, `beta`, `gamma`, rank-to-circuit synthesis |
| `Papers/arxiv_2308_11146/RectOmegaAPI.lean` | Rectangular Strassen rank extraction, monotonicity, `S_3` symmetry, homogeneity, subadditivity, convexity, `beta(4)`–`beta(16)` (including `beta_eight`) |
| `Papers/arxiv_2308_11146/SchonhageRect.lean` | Schönhage's order-2 border-rank-10 degeneration for `⟨3,1,3⟩ ⊕ ⟨1,4,1⟩`, `ω(1, 1/6, 1) ≤ 141/70`, `ω(1, 2/3, 1) ≤ 3018/1400`, Table 1 rectangular exponent bounds |
| `Papers/arxiv_2308_11146/CliqueMethods.lean` | Extension method (`extensionCountCliquesM`), auxiliary graph `cliqueAuxGraph`, general `k`-clique counting identities, tripartite and square circuit trace specs |
| `Papers/arxiv_2308_11146/SparseFastCliques.lean` | Circuit-backed Alon–Yuster–Zwick (`O(m^{2τ/(τ+1)})`, `ayzLowDegCountM`) triangle counting and Kloks–Kratsch–Müller (`O(m^{(τ+1)/2})`) `K_4` counting |
| `Papers/arxiv_2308_11146/SmallCliques.lean` | Itai–Rodeh, Nešetřil–Poljak, dense and sparse Eisenbrand–Grandoni (`EG04` Thm 2 for `ℓ ≥ 6`), General Cases (i)–(iii), Edge Count Method (`4j`, `3j`) |
| `Papers/arxiv_2308_11146/Table1Bounds.lean` | Arboricity dominance intervals `I_j`, concrete examples (`ℓ = 8, 10, 12, 16`), Table 1 dense/sparse/arboricity bounds (including parametric `ℓ = 5, 8` & sharpened `ℓ = 10, 14`), source-note witnesses, non-degenerate graph witnesses |

## Paper-to-Lean Coverage

All declarations reside in `namespace Papers.arxiv_2308_11146`.

| Paper item (`main.tex`) | Lean declaration(s) |
|---|---|
| Arboricity of `K_n` (`main.tex:281`) | `arboricity_completeGraph`, `arboricity_completeGraph_le_one` |
| Theorem 1 / Nash–Williams–Tutte (`main.tex:285–288`) | `theorem_1_nashWilliams_multigraph`, `nashWilliams_simpleGraph` |
| Degeneracy–arboricity bounds (`main.tex:290–295`) | `orientationDegeneracy_eq_degeneracy`, `arboricity_le_degeneracy`, `degeneracy_le_two_mul_arboricity_sub_one` |
| Triangle-free high-arboricity `K_{⌊n/2⌋,⌈n/2⌉}` (`main.tex:296–298`) | `cliqueFinset_three_completeBipartite`, `arboricity_balancedCompleteBipartite_ge` |
| Corollary 1 (`main.tex:368–371`) | `corollary_1_triangle_count_arboricity`, `corollary_1_triangle_count_edges` |
| Algorithm `Hybrid(G)` (`main.tex:425–437`) | `HybridGraphRep`, `hybridListTrianglesM`, `hybridListTrianglesFullM`, `hybridListTrianglesM_nodup`, `mem_hybridListTrianglesM_iff`, `length_hybridListTrianglesM_eq_card_cliqueFinset_three`, `hybridListTrianglesM_time_eq_edgeMinDegSum`, `hybridListTrianglesFullM_spec`, `hybridListTrianglesFullM_time_eq` |
| Chiba–Nishizeki decomposition `F(G) ≤ 2mα` (`main.tex:469–471`) | `edgeMinDegSum_le_two_mul_edges_mul_arboricity`, `hybridListTrianglesM_time_bounds`, `hybridListTrianglesFullM_time_bounds` |
| Arboricity upper bounds (`main.tex:476–478`) | `arboricity_le_ceil_sqrt_two_mul_edges_add_card`, `arboricity_le_ceil_one_add_sqrt_two_mul_edges`, `arboricity_le_two_mul_sqrt_edges` |
| Lemma 1 (`main.tex:483–504`) | `lemma_1_edgeMinDegSum_le` |
| Chiba–Nishizeki `K_ℓ` count & listing (`main.tex:510–511, 577`) | `card_cliqueFinset_le_two_mul_arboricity_pow_mul_edges`, `card_cliqueFinset_le_edges_rpow`, `degeneracyListCliquesM`, `degeneracyListCliquesFullM`, `degeneracyListCliquesFullM_ret`, `degeneracyListCliquesFullM_time_le`, `exists_chibaNishizeki_listCliquesM`, `exists_chibaNishizeki_listCliquesFullM` |
| Lemma 2 (`main.tex:517–530`) | `triangleExtremalGraph`, `lemma_2_theta_triangles` |
| Lemma 3 (`main.tex:533–567`) & Fig. 1 | `arboricityCliqueGraph`, `lemma_3_tight_clique_count`, `lemma_3_all_b`, `lemma_3_small_arboricity_obstruction`, `figure_1_witness` |
| Extension method & `ℓ = 5` note (`main.tex:593–612, 864–867`) | `commonNeighborhoodSubgraph`, `sum_card_cliqueFinset_commonNeighbors`, `extensionCountCliquesM`, `extensionCountCliquesM_spec`, `extension_k5_note` |
| Auxiliary graph `H`, `β(ℓ)`, `γ(ℓ)` (`main.tex:614–655`) | `cliqueAuxGraph`, `factorial_mul_card_cliqueFinset_cliqueAuxGraph`, `rectOmega`, `beta`, `gamma`, `beta_le_gamma`, `beta_three_mul`, `beta_eight` |
| `IR78`, `AYZ97`, `KKM00`, `NP85`, `EG04` (`main.tex:171–187, 616–667`) | `itaiRodeh_triangle_complexity`, `ayzLowDegStepM`, `ayzLowDegCountM`, `ayzLowDegCountM_ret`, `ayzLowDegCountM_time_le`, `ayz_triangle_count_complexity`, `kkm_k4_count_complexity`, `nesetrilPoljak_clique_complexity`, `eisenbrandGrandoni_dense_clique_complexity`, `eisenbrandGrandoni_sparse_clique_complexity` |
| General Cases (i), (ii), (iii) (`main.tex:679–803`) | `generalCase_i_three_mul`, `generalCase_ii_three_mul_add_one`, `generalCase_iii_three_mul_add_two` |
| Dominance intervals `I_j` (`main.tex:673–799`) | `arboricityInterval`, `arboricityInterval_lt_half_iff`, `arboricityInterval_dominates`, `arboricityInterval_concrete_subintervals`, `arboricityInterval_at_two` |
| Edge Count Method (`ℓ = 4j, 3j`, `main.tex:923–944`) | `edgeCountMethod_four_mul`, `edgeCountMethod_three_mul`, `edgeCount_dominates_ell8`, `edgeCount_dominates_ell12_ell16` |
| Table 1 & examples (`main.tex:812–920`) | `rectOmega_one_sixth_one_le`, `rectOmega_one_two_thirds_one_le`, `table1_exponent_bounds`, `table1_exponent_bounds_sharpened`, `beta_eight_le_of_rectOmega_two_thirds`, `table1_dense_bounds`, `table1_ell5_parametric`, `table1_ell8_parametric`, `table1_sparse_exponents_strict`, `table1_sparse_ell10_ell14_sharpened`, `table1_arboricity_exponents`, `concrete_examples_ell10_ell12` |

## Formalization Notes

1. **Arboricity of the single-vertex complete graph `K_1` (`main.tex:281`, `arXiv:2308.11146`)**:
   The text states $\alpha(K_n) = \lceil n/2 \rceil$. For $n \ge 2$ this identity holds (`arboricity_completeGraph`). For $n = 1$, $K_1$ has no edges and is partitioned into $0$ forests, so $\alpha(K_1) = 0 \ne 1 = \lceil 1/2 \rceil$, witnessed by `Papers.arxiv_2308_11146.completeGraph_one_arboricity_eq_zero` (with the `n ≤ 1` case handled by `arboricity_completeGraph_le_one`).

2. **Small-arboricity boundary in Lemma 3 (`main.tex:533–538`, `arXiv:2308.11146`)**:
   Lemma 3 asserts that for every fixed $\ell \ge 3$, $n$, and $b \le n/2$, there exists a graph of order $n$ with $\alpha \le b$ containing $\Omega(\alpha^{\ell - 2} m)$ copies of $K_\ell$. For $b < \lceil \ell/2 \rceil$, every graph with $\alpha(G) \le b$ is $K_\ell$-free (proved in `Papers.arxiv_2308_11146.lemma_3_small_arboricity_obstruction`), because $\alpha(K_\ell) = \lceil \ell/2 \rceil$. In that regime the inequality $\#K_\ell \ge c \cdot \alpha^{\ell-2} m$ holds vacuously only for the edgeless graph ($m = 0$, $\alpha = 0$, formalized in `lemma_3_all_b`). For the non-degenerate range $\lceil \ell/2 \rceil \le b \le n/2$ (and $n \ge 3b/2$), the paper's construction `arboricityCliqueGraph` yields $m > 0$, $\alpha = \Theta(b)$, and $\#K_\ell = \Omega((2b)^{\ell-2} m)$ (`lemma_3_tight_clique_count`), matching Figure 1 (`figure_1_witness`).

3. **Abbreviated intermediate inequality in General Cases (ii) and (iii) at `j = 2` (`main.tex:746, 784`, `arXiv:2308.11146`)**:
   In comparing $\alpha^{(j-2)\omega + r} m^\omega$ against $m^{(j\omega + r)/2}$ for $r \in \{1, 2\}$ with $\alpha = \Theta(m^x)$, lines 746 and 784 abbreviate the exponent inequality as $((j-2)x + 1)\omega < j\omega / 2$ (omitting the $+rx$ and $+r/2$ terms). At $j = 2$, this abbreviated form reduces to $\omega < \omega$, which is false for every $x$ (`Papers.arxiv_2308_11146.abbreviated_inequality_counterexample_j2`). The un-abbreviated exponent inequality $((j-2)x + 1)\omega + rx < (j\omega + r)/2$ rearranges to $((j-2)\omega + r)(x - 1/2) < 0$, which holds for all $j \ge 2$ and $r \in \{1, 2\}$ precisely when $x < 1/2$ (`arboricityInterval_lt_half_iff` and `arboricityInterval_dominates`).

4. **Table 1 numerical bounds and `ℓ = 5, 8, 10, 14` notes (`main.tex:812–918`, `arXiv:2308.11146`)**:
   - Combining `CslibFrontier`'s verified $\omega \le 9/4$ (`omega_le_nine_quarters`) with our first-principles Schönhage degeneration $\omega(1, 1/6, 1) \le 141/70$ (`rectOmega_one_sixth_one_le`) and convexity of `rectOmega` strictly proves every Table 1 dense, sparse, and arboricity-sensitive numerical exponent in the bundled February 11, 2024 `main.tex` for $\ell = 3, 4$ and $\ell \in \{6, \dots, 16\}$ unconditionally (including $\beta(11)/2 \le 4.359 < 4.372 < 4.373$, covering both the `4.372` entry in Table 1 at `main.tex:825` and the `4.373` derivation at `main.tex:893`).
   - Later revisions of `arXiv:2308.11146` sharpen the sparse Table 1 cutoffs using `[ADW+25]` / `[GU18]` rectangular matrix multiplication bounds to $3.199$ ($\ell = 8$), $3.976$ ($\ell = 10$), and $5.552$ ($\ell = 14$). Our square-block and convexity bounds already prove $\beta(10)/2 \le 31/8 = 3.875 < 3.976$ and $\beta(14)/2 \le 11/2 = 5.5 < 5.552$ unconditionally (`table1_exponent_bounds_sharpened` and `table1_sparse_ell10_ell14_sharpened`), and $\beta(8)/2 \le 4527/1400 < 3.234 < 3.251$ (`rectOmega_one_two_thirds_one_le`); the `[ADW+25]` $\ell = 8$ entry $O(m^{3.199})$ is formalized parametrically from $\omega(1, 2/3, 1) \le u$ in `table1_ell8_parametric` and `beta_eight_le_of_rectOmega_two_thirds`.
   - For $\ell = 5$, the same first-principles bound proves $\beta(5) = \omega(1, 2, 2) \le 4.218 < 4.220$ unconditionally (`table1_dense_bounds`), beating `[EG04]`'s `4.220`, while the tighter `[VXXZ24]` entry $O(n^{4.086})$ is formalized parametrically from $\omega(1, 1/2, 1) \le 2.043$ in `table1_ell5_parametric` and `beta_five_le_of_rectOmega_one_half`.
   - In `main.tex:828`, Table 1 writes $O(\alpha^{11} m)$ for the Chiba–Nishizeki bound at $\ell = 14$ (where $\alpha^{\ell-2} m = \alpha^{12} m$), and `main.tex:909` writes $\omega(4, 4, 5)$ where the surrounding lines 907–909 compute $\beta(14) = \omega(5, 4, 5) = 5\omega(1, 0.8, 1)$. Both exact formulas are verified in `card_cliqueFinset_le_two_mul_arboricity_pow_mul_edges` and `beta_fourteen`.

5. **Full-cost `TimeM` and auxiliary-graph accounting**:
   Alongside the core inner-loop models (`hybridListTrianglesM`, `degeneracyListCliquesM`), the formalization explicitly models:
   - `orderedEdgesFromAdjM` and `hybridListTrianglesFullM` charging $n + 3m + F(G)$ total operations (edge-list extraction from adjacency lists, outer edge loop, and inner adjacency-matrix checks), proved bounded by $7m\alpha(G)$ and $9m^{3/2}$ on graphs without isolated vertices (`hybridListTrianglesFullM_time_eq`, `hybridListTrianglesFullM_time_bounds`);
   - `degeneracyListCliquesFullM` charging $n + 2m$ preprocessing plus $O(\ell^2)$ verification per candidate subset (`degeneracyListCliquesFullM_time_le`, `exists_chibaNishizeki_listCliquesFullM`);
   - `ayzLowDegCountM` explicitly implementing the low-degree triangle scan in `ayz_triangle_count_complexity` within $2 \sum_{u \in H^c} \deg(u)^2$ operations (`ayzLowDegCountM_ret`, `ayzLowDegCountM_time_le`);
   - explicit Chiba–Nishizeki construction cost `auxWork` for `cliqueAuxGraph G j` (building $K_j$ and $K_{2j}$ lists, indexing $W$, and building $E(H)$) inside both `edgeCountMethod_four_mul` and `edgeCountMethod_three_mul`.
