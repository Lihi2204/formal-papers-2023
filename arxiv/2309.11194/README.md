# The Level Matrix of a Tree and Its Spectrum

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Audace A. V. Dossou-Olory, *"The level matrix of a tree and its spectrum"* (`arXiv:2309.11194v1`).

## Formalization Notes

All new propositions, lemmas, theorems, and corollaries in Sections 1 and 2 of Audace A. V. Dossou-Olory, *"The level matrix of a tree and its spectrum"* (`arXiv:2309.11194v1`), hold as stated and are formalized directly (with minor $n \geq 2$ edge-case conventions for Lemma 1 and Theorem 6 and the symmetric specialization of the cited Theorem 1 noted below). In Section 3 (*Concluding comments*), two summary statements omit a multiplicity or minimality qualifier from the results they cite; both counterexamples to the literal wording and the corresponding sharp characterizations are formalized in `Papers/arxiv_2309_11194/ConcludingSpectral.lean`.

---

### 1. Distinct vs. Multiplicity-Counted Nonzero Level Eigenvalues (`arXiv:2309.11194v1`, Section 3, `main.tex` line 711)

- **Source statement**: In Section 3 (`main.tex`, line 711), summarizing Theorem 11, the text states:
  > *"In Theorem 11 we have shown that the rooted star $S_n$ is the only tree having precisely two distinct nonzero level eigenvalues."*
- **Mathematical note**: Theorem 11 (`main.tex`, lines 582–584) characterizes central rooted stars $S_n$ ($n > 2$) as the unique rooted trees for which $0$ has eigenvalue multiplicity $n - 2$, i.e., having $2$ nonzero level eigenvalues **counted with multiplicity**. When multiplicity is not counted, any rooted tree of maximum level $d = 2$ whose $3 \times 3$ equitable level-quotient matrix has a repeated negative eigenvalue also has $2$ distinct nonzero level eigenvalues (`1` positive Perron eigenvalue and `1` repeated negative eigenvalue of multiplicity $2$).
- **Counterexample (`Papers.arxiv_2309_11194.counterexample_section3_two_distinct_nonzero_fin6`)**: Let `starSubdividedSix : SimpleGraph (Fin 6)` be the $6$-vertex tree obtained from a $5$-vertex star centered at $0$ (with leaves $1, 2, 3, 4$) by attaching leaf $5$ to vertex $4$. Rooted at $0$, its vertex levels are $(0, 1, 1, 1, 1, 2)$ and its level characteristic polynomial (`charpoly_levelMatrix_starSubdividedSix`) is
  $$X^3 (X - 4)(X + 2)^2.$$
  Hence `levelSpectrum starSubdividedSix 0 \ {0} = {4, -2}` has cardinality $2$, while `(starSubdividedSix, 0)` is neither a central rooted star nor isomorphic to any unrooted star graph.
- **Formalized characterization (`Papers.arxiv_2309_11194.card_ne_zero_levelEigenvalues_eq_two_iff_isRootedStar`)**: For every finite rooted tree `(G, r)` with `2 < Fintype.card V`, `(Finset.univ.filter fun i ↦ levelEigenvalues G r i ≠ 0).card = 2 ↔ IsRootedStar G r`.

---

### 2. Minimality Condition in the Rank-One Matrix Product Corollary (`arXiv:2309.11194v1`, Section 3, Corollary 3, `main.tex` lines 717–724)

- **Source statement**: Section 3, Corollary 3 (`main.tex`, lines 717–724, stated as a consequence of R. Liu and W. C. Shiu, *Discrete Appl. Math.* 186 (2015), 168–175, Theorem 2.1) states that for a rooted tree $T$ on $n > 1$ vertices with unit Perron vector $\boldsymbol{x}$ of $L(T)$ and any integer $2 \leq k \leq n$, $L(T)$ has $k$ distinct eigenvalues if and only if there exist $k - 1$ pairwise distinct real numbers $\alpha_2, \dots, \alpha_k < \rho_L(T)$ satisfying
  $$\prod_{2 \leq j \leq k} (L(T) - \alpha_j I_n) = \prod_{2 \leq j \leq k} (\rho_L(T) - \alpha_j) \boldsymbol{x}\boldsymbol{x}^T,$$
  and that $\rho_L(T), \alpha_2, \dots, \alpha_k$ are then the $k$ distinct eigenvalues of $L(T)$.
- **Mathematical note**: Because $L(T)$ is real symmetric with simple Perron eigenvalue $\rho_L(T)$ and unit Perron vector $\boldsymbol{x}$, $P(L(T)) = P(\rho_L(T)) \boldsymbol{x}\boldsymbol{x}^T$ for $P(X) = \prod_{j=2}^k (X - \alpha_j)$ holds if and only if every eigenvalue of $L(T)$ other than $\rho_L(T)$ is a root of $P$ (`prod_list_ofFn_sub_smul_one_eq_vecMulVec_iff`). Multiplying both sides by $(L(T) - \beta I_n)$ for any extra scalar $\beta < \rho_L(T)$ outside the spectrum preserves the identity because $(L(T) - \beta I_n)\boldsymbol{x}\boldsymbol{x}^T = (\rho_L(T) - \beta)\boldsymbol{x}\boldsymbol{x}^T$. In Liu and Shiu (2015, Theorem 2.1), $k$ is characterized as the **smallest** integer admitting such a product.
- **Counterexample (`Papers.arxiv_2309_11194.counterexample_section3_cor_starGraph_fin4`)**: On the $4$-vertex central rooted star `G = SimpleGraph.starGraph (0 : Fin 4)` rooted at $0$ ($n = 4 > 1$), `levelSpectrum G 0 = {√3, 0, -√3}` has $3$ distinct eigenvalues and $\rho_L(G) = \sqrt{3}$. Taking $k = 4$ ($2 \leq 4 \leq 4$) and $\alpha = (0, -\sqrt{3}, -1)$ gives $3$ pairwise distinct real numbers strictly below $\sqrt{3}$ satisfying the rank-one product identity, yet `(levelSpectrum G 0).ncard ≠ 4` and $-1 \notin \mathrm{levelSpectrum}(G, 0)$.
- **Formalized characterizations**:
  1. **Upper-bound equivalence (`Papers.arxiv_2309_11194.ncard_levelSpectrum_le_iff_exists_prod_eq_vecMulVec`)**: The existence of $k - 1$ pairwise distinct $\alpha_j < \rho_L(T)$ satisfying the rank-one product identity is equivalent to `(levelSpectrum G r).ncard ≤ k`.
  2. **Minimal-$k$ characterization (`Papers.arxiv_2309_11194.ncard_levelSpectrum_eq_iff_minimal_prod_eq_vecMulVec`)**: Restoring the minimality condition of Liu–Shiu (2015, Theorem 2.1), `(levelSpectrum G r).ncard = k` holds if and only if $k$ is the smallest integer $\geq 2$ admitting such $\alpha_2, \dots, \alpha_k$.
  3. **Spectral-membership characterization (`Papers.arxiv_2309_11194.ncard_levelSpectrum_eq_iff_exists_mem_prod_eq_vecMulVec`)**: Requiring in addition $\alpha_j \in \mathrm{levelSpectrum}(G, r)$ characterizes `(levelSpectrum G r).ncard = k` and yields `levelSpectrum G r = insert (levelSpectralRadius G r) (Set.range α)`.

---

### 3. Minor Conventions and Cited-Result Specializations

- **Theorem 1 (Perron–Frobenius Theorem, cited from Meyer 2000)**: The general non-symmetric textbook Perron–Frobenius theorem is not restated in full generality; instead, all symmetric nonnegative irreducible instances required by the paper (`levelMatrix` and `distanceMatrix`) are proved under standard Lean axioms via `PaperLib.LinearAlgebra.Matrix.SymmetricPerron`.
- **Lemma 1 (Irreducibility of $L(T)$)**: For a $1$-vertex tree ($n = 1$), $L(T)$ is the $1 \times 1$ zero matrix. The formalization proves the non-existence of a zero-block bipartition (`not_exists_bipartition_levelMatrix_eq_zero`) for all $n \geq 1$ and proves `Matrix.IsIrreducible` (`isIrreducible_levelMatrix`) under `[Nontrivial V]` ($n \geq 2$).
- **Theorem 6 (Rooted path maximization and hyperbolic formula)**: The maximization of $\rho_L(T)$ by the rooted path $P_n$ (`levelSpectralRadius_le_pathGraph`, `levelSpectralRadius_eq_pathGraph_iff_isRootedPath`) is proved for all $n \geq 1$. The hyperbolic formula $\rho_L(P_n) = 1 / (\cosh t - 1)$ with $t > 0$ satisfying $\tanh(t/2)\tanh(nt/2) = 1/n$ (`IsRootedPath.levelSpectralRadius_eq_inv_cosh_sub_one`, `existsUnique_pos_tanh_mul_tanh_eq_inv_nat`) carries the explicit guard $n \geq 2$, since for $n = 1$ the equation $\tanh^2(t/2) = 1$ has no positive real solution (`not_exists_pos_tanh_mul_tanh_eq_one`).

## Source & Attribution

- **Title**: *The level matrix of a tree and its spectrum*
- **Author(s)**: Audace A. V. Dossou-Olory
- **Copyright**: Copyright © 2023 Audace A. V. Dossou-Olory (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2309.11194 (`arXiv:2309.11194v1`, submitted 2023-09-20); arXiv math.CO (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, propositions, theorems, corollaries, and concrete tree examples in Sections 1–3 of `arXiv:2309.11194v1` are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), inside `namespace Papers.arxiv_2309_11194`:

- **Canonical carriers**: Rooted trees are modeled directly via `G : SimpleGraph V` (`G.IsTree`) with root vertex `r : V` and graph-theoretic vertex level `vertexLevel G r u = G.dist r u`. The level matrix `levelMatrix G r : Matrix V V ℝ` has `(u, v)`-entry `|(vertexLevel G r u : ℝ) - (vertexLevel G r v : ℝ)|`, compared directly against `G.distanceMatrix ℝ`, `SimpleGraph.starGraph r`, and `SimpleGraph.pathGraph n`.
- **Self-contained proofs of cited results**: External results used in the paper — symmetric Perron–Frobenius instances of Theorem 1, negative definiteness of the path distance matrix on the zero-sum hyperplane (Graham–Pollak / Bapat), Ruzieh–Powers's hyperbolic formula $\rho_D(P_n) = 1 / (\cosh t - 1)$ (for $n \geq 2$) and tree distance spectral radius maximization, Cauchy eigenvalue interlacing, and Lupas's real-root inequalities — are proved under standard Lean axioms without extra assumptions. Theorem 15 is proved directly via Cauchy–Schwarz after omitting a zero eigenvalue.
- **Section 3 notes and open problems**: Two concluding Section 3 statements require minor hypotheses to match their cited sources (counting nonzero eigenvalues with multiplicity on line 711, and including the minimality or spectral-membership condition of Liu–Shiu 2015, Theorem 2.1 in Corollary 3 on lines 717–724); both counterexamples and sharp characterizations are proved in `ConcludingSpectral.lean` and documented in `## Formalization Notes`. Open research Questions 1–4 and Problem 1 in Section 3 are exploratory problem statements and are not assumed anywhere.

## Section-to-Module Mapping

| Paper section (`arXiv:2309.11194v1`) | Lean module | Key formalized results |
|:--- |:--- |:--- |
| Section 1, Figure 1, Section 2 (Props 1–2, Cor 1, Lemmas 1 & 3) | `Papers/arxiv_2309_11194/Defs.lean` | `vertexLevel`, `maxLevel`, `levelMatrix`, `IsRootedPath`, `IsRootedStar`, `levelEigenvalues`, `levelSpectrum`, `levelSpectralRadius`, `levelIndex`, `sumSqLevelDiff`, `levelEnergy`, `levelMultiplicity`, `rayleighQuotient`, `levelPerronVec`, `fig1Tree`, `charpoly_levelMatrix_fig1Tree`, `isIrreducible_levelMatrix`, `levelMatrix_le_distanceMatrix`, `levelMatrix_eq_distanceMatrix_iff_isRootedPath` |
| Cited distance-spectrum & root-bound foundations (Theorem 6, Lemma 4, Theorems 10–11) | `Papers/arxiv_2309_11194/PathDistanceSpectrum.lean` | `distSpectralRadius`, `dotProduct_distanceMatrix_pathGraph_eq_neg_two_mul_sum_sq`, `card_neg_eigenvalues₀_distanceMatrix_pathGraph`, `det_distanceMatrix_pathGraph_ne_zero`, `existsUnique_pos_tanh_mul_tanh_eq_inv_nat`, `distSpectralRadius_pathGraph_eq_inv_cosh_sub_one`, `distSpectralRadius_le_pathGraph_of_isTree`, `lupas_root_bounds`, `lupas_monic_splits_root_bounds` |
| Subsection 2.1 (Lemma 2, Theorems 2–9, Display (2)) | `Papers/arxiv_2309_11194/SpectralRadiusBounds.lean` | `levelRowSum_sub_levelRowSum_eq`, `two_div_card_mul_levelIndex_le_levelSpectralRadius`, `two_div_card_mul_levelIndex_eq_levelSpectralRadius_iff`, `sqrt_mean_sq_levelRowSum_le_levelSpectralRadius`, `sqrt_sum_sq_secondLevelRowSum_div_le_levelSpectralRadius`, `levelSpectralRadius_starGraph_le`, `levelSpectralRadius_eq_sqrt_card_sub_one_iff_isRootedStar`, `levelSpectralRadius_le_pathGraph`, `levelSpectralRadius_eq_pathGraph_iff_isRootedPath`, `sup_quotientRoot_le_levelSpectralRadius`, `sq_levelEigenvalues_le_card_sub_one_div_card_mul_sumSqLevelDiff`, `levelEigenvalues_zero_mem_Icc`, `levelEigenvalues_last_mem_Icc`, `levelEigenvalues_mem_Icc_of_mem_Icc`, `levelSpectrum_subset_Icc` |
| Subsection 2.2 (Theorems 10–15, Corollary 2, Display (3)) | `Papers/arxiv_2309_11194/EnergyMultiplicity.lean` | `lupas_abs_levelEigenvalues_bounds`, `levelMultiplicity_zero_le`, `charpoly_levelMatrix_of_isRootedStar`, `charpoly_levelMatrix_of_isNonCentralRootedStar`, `levelMultiplicity_zero_eq_card_sub_two_iff_isRootedStar`, `deleteLeaf`, `deleteLeafRoot`, `abs_levelMultiplicity_sub_deleteLeaf_le_one`, `levelMultiplicity_zero_eq`, `card_pos_levelEigenvalues_eq_one`, `card_neg_levelEigenvalues_eq_maxLevel`, `levelMultiplicity_zero_sub_deleteLeaf_mem`, `levelEnergy_eq_two_mul_levelSpectralRadius`, `levelEnergy_eq_pathGraph_iff_isRootedPath`, `levelEnergy_le_sqrt_card_mul_sumSqLevelDiff`, `levelEnergy_le_sqrt_card_sub_one_mul_sumSqLevelDiff_of_not_isRootedPath` |
| Section 3 (Concluding comments, Corollary 3, and joint benchmark) | `Papers/arxiv_2309_11194/ConcludingSpectral.lean` | `two_le_ncard_levelSpectrum_sdiff_zero`, `card_ne_zero_levelEigenvalues_eq_two_iff_isRootedStar`, `counterexample_section3_two_distinct_nonzero_fin6`, `exists_rooted_tree_mem_levelSpectrum_sqrt`, `exists_rooted_tree_levelEnergy_eq_two_mul`, `isIntegral_mem_levelSpectrum`, `isIntegral_levelEnergy`, `exists_int_of_rat_mem_levelSpectrum`, `prod_list_ofFn_sub_smul_one_eq_vecMulVec_iff`, `counterexample_section3_cor_starGraph_fin4`, `ncard_levelSpectrum_le_iff_exists_prod_eq_vecMulVec`, `ncard_levelSpectrum_eq_iff_minimal_prod_eq_vecMulVec`, `ncard_levelSpectrum_eq_iff_exists_mem_prod_eq_vecMulVec`, `fig1Tree_joint_benchmark` |
