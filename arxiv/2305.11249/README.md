# Binomial Cayley Graphs and Applications to Dynamics on Finite Spaces (`arXiv:2305.11249`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Binomial Cayley Graphs and Applications to Dynamics on Finite Spaces* by
Bernat Bassols-Cornudella and Francesco Viganò (`arXiv:2305.11249`, *Algebraic Combinatorics*,
DOI: `10.5802/alco.361`).

## Formalization Notes

Notes on minor boundary and scaling points encountered while formalizing Bernat Bassols-Cornudella
and Francesco Viganò, *Binomial Cayley Graphs and Applications to Dynamics on Finite Spaces*
(`arXiv:2305.11249`, `accepted_arxiv.tex`, DOI: `10.5802/alco.361`).

### 1. Corollary 4.9(ii) at the Boundary Case $k = n$ (`accepted_arxiv.tex`, line 706)

- **Source statement** (Corollary 4.9, lines 702–708 of
  `arXiv:2305.11249`): In the Section 4.2 parameter regime $0 \le k \le n$ (stated explicitly in
  Section 5 on line 748; note Section 4 line 536 defines $\mathcal{Z}_k$ for all $k \in \mathbb{N}$),
  Corollary 4.9 states that the spectrum of $\mathbf{A}_{\mathrm{Bin}}((\mathbb{Z}_m)^n, \mathcal{Z}, k)$
  consists of:
  (i) $0$ with multiplicity $\sum_{t < n - k} \binom{n}{t} (m - 1)^{n - t}$, and
  (ii) for $t \in \{n - k, \dots, n\}$, the eigenvalue $m^{n - k} \binom{t}{n - k}$ with
  multiplicity $\binom{n}{t} (m - 1)^{n - t}$.
- **Boundary behavior at $k = n$**: When $k < n$, the map $t \mapsto m^{n - k} \binom{t}{n - k}$
  is strictly increasing on $\{n - k, \dots, n\}$, so distinct values of $t = \mathcal{Z}(\mathbf{y})$
  yield distinct eigenvalues and each has multiplicity $\binom{n}{t} (m - 1)^{n - t}$. At the
  boundary $k = n$, however, $m^{n - n} \binom{t}{0} = 1$ for every $t \in \{0, \dots, n\}$
  ($\mathbf{A}_{\mathrm{Bin}}((\mathbb{Z}_m)^n, \mathcal{Z}, n) = I_{m^n}$), so all $t$-slices
  merge into the single eigenvalue $1$ of total multiplicity
  $\sum_{t = 0}^n \binom{n}{t} (m - 1)^{n - t} = m^n$ rather than $\binom{n}{t} (m - 1)^{n - t}$.
  (Note that the kernel-dimension and rank formulas on lines 710–716 remain valid for all
  $0 \le k \le n$, including $k = n$.)
- **Formalized counterexample and repair** (`Papers/arxiv-2305.11249/CyclicPowerSpectrum.lean`):
  - `Papers.arxiv_2305_11249.cor_rank_Zm_n_kn_counterexample`: for $m = 2, n = 2, k = 2, t = 0$,
    the eigenvalue $2^{2 - 2} \binom{0}{2 - 2} = 1$ of
    $\mathbf{A}_{\mathrm{Bin}}((\mathbb{Z}_2)^2, \mathcal{Z}, 2)$ has real eigenspace dimension
    $4$, whereas $\binom{2}{0} (2 - 1)^{2 - 0} = 1 \neq 4$.
  - `Papers.arxiv_2305_11249.finrank_eigenspace_realRightWalkMatrix_zeroCoordWeight_of_lt`: proves
    the multiplicity formula $\binom{n}{t} (m - 1)^{n - t}$ under `[NeZero m]`, $k < n$, and
    $n - k \le t$.
  - `Papers.arxiv_2305_11249.hasEigenvalue_realRightWalkMatrix_zeroCoordWeight_of_lt` and
    `Papers.arxiv_2305_11249.spectrum_realRightWalkMatrix_zeroCoordWeight_of_lt`: prove under
    $2 \le m$ and $k < n$ that each $m^{n - k} \binom{t}{n - k}$ ($n - k \le t \le n$) is an
    eigenvalue and that the full spectrum equals
    $\{0\} \cup \{m^{n - k} \binom{t}{n - k} \mid n - k \le t \le n\}$.
  - `Papers.arxiv_2305_11249.finrank_eigenspace_realRightWalkMatrix_zeroCoordWeight_self` and
    `Papers.arxiv_2305_11249.spectrum_realRightWalkMatrix_zeroCoordWeight_self`: prove that for
    $k = n$ (`[NeZero m]`), the spectrum collapses to $\{1\}$ with eigenspace dimension $m^n$.

### 2. Remark 5.4 Scaling Factor along the Kernel Direction (`accepted_arxiv.tex`, line 824)

- **Source statement** (Remark 5.4, lines 809–825 of `arXiv:2305.11249`): For
  $k = 1$, $n = m = 2$, $\Sigma = \Sigma_{\mathrm{all}}$, kernel generator $v = (1, -1, -1, 1)$,
  and uniform distribution $\mu = (1/4, 1/4, 1/4, 1/4)$, line 824 writes the two boundary
  intersection points of $(\mu + \ker M^1) \cap \Delta$ as
  $\mu_{14} = \mu + v/2 = (1/2, 0, 0, 1/2)$ and $\mu_{23} = \mu - v/2 = (0, 1/2, 1/2, 0)$.
- **Scaling check**: Since $\mu$ has entries $1/4$ and $v = (1, -1, -1, 1)$ has entries $\pm 1$,
  $\mu + v/2 = (3/4, -1/4, -1/4, 3/4) \notin \Delta$ and
  $\mu - v/2 = (-1/4, 3/4, 3/4, -1/4) \notin \Delta$. The stated boundary points
  $(1/2, 0, 0, 1/2)$ and $(0, 1/2, 1/2, 0)$ are $\mu + v/4$ and $\mu - v/4$, corresponding to the
  parameter interval $t \in [-1/4, 1/4]$ in $\mu + t v \in \Delta$.
- **Formalized counterexamples and repair** (`Papers/arxiv-2305.11249/ParticleBox.lean`):
  - `Papers.arxiv_2305_11249.rmk122Uniform_add_half_notMem_stdSimplexSet` and
    `Papers.arxiv_2305_11249.rmk122Uniform_sub_half_notMem_stdSimplexSet`: prove that
    $\mu + (1/2) v \notin \Delta$ and $\mu - (1/2) v \notin \Delta$.
  - `Papers.arxiv_2305_11249.mem_solutionSet_two_one_uniform_iff`,
    `Papers.arxiv_2305_11249.rmk122Uniform_add_quarter_mem`, and
    `Papers.arxiv_2305_11249.rmk122Uniform_sub_quarter_mem`: characterize
    $(\mu + \ker M^1) \cap \Delta = \{\mu + t v \mid -1/4 \le t \le 1/4\}$ and verify the boundary
    endpoints $\mu + v/4 = (1/2, 0, 0, 1/2)$ and $\mu - v/4 = (0, 1/2, 1/2, 0)$.

## Source & Attribution

- **Title**: *Binomial Cayley Graphs and Applications to Dynamics on Finite Spaces*
- **Author(s)**: Bernat Bassols-Cornudella, Francesco Viganò
- **Copyright**: Copyright © 2023 Bernat Bassols-Cornudella, Francesco Viganò (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2305.11249 (`arXiv:2305.11249v2`); DOI: https://doi.org/10.5802/alco.361; *Algebraic Combinatorics* (Centre Mersenne)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, lemma, proposition, theorem, corollary, worked example, and mathematical remark
in `accepted_arxiv.tex` is formalized in
`namespace Papers.arxiv_2305_11249` and verified under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms, zero `megatheorem`s, and
zero unproved conjecture or preprint hypotheses. Two minor boundary/scaling repairs in Corollary
4.9(ii) (the $k = n$ collapse) and Remark 5.4 ($\mu \pm v/4$ versus $\mu \pm v/2$) are documented
with compiling counterexamples in `## Formalization Notes`.

## Shared Mathematical Prerequisites (`PaperLib/`)

- `PaperLib/RepresentationTheory/Character/NormalCayleySpectrum.lean`: normal Cayley walk
  matrices (`TauCeti.rightWalkMatrix`, `RepresentationTheory.realRightWalkMatrix`), character
  formula for eigenvalues (`RepresentationTheory.cayleyEigenvalue`), complex/real eigenspace
  multiplicity sums, and algebraic-integer integrality for $\mathbb{Z}$-valued normal weights.
- `PaperLib/Topology/Dimension/SimplexSlice.lean`: standard probability simplices
  (`TopologicalSpace.stdSimplexSet`), open interiors (`stdSimplexInterior`), open codimension-$1$
  facets (`stdSimplexCodimOneFacet`), Lebesgue covering dimension (`coveringDim`), and exact
  covering dimension of affine slices $(p^* + W) \cap \Delta$ for zero-sum subspaces
  $W \le \mathrm{Submodule.zeroSum}$.

## Paper Module Map (`Papers/arxiv-2305.11249/`)

| Module | Sections | Main Formalized Content |
|:--- |:--- |:--- |
| `WeightedCayley.lean` | 2, 6.1, 6.2 | `SimpleGraph.rightCayley` indicator recovery, `IsNormalWeight`, `binomialWeight`, Theorem 2.1 (`hasEigenvalue_rightWalkMatrix_of_isNormalWeight`), Remark 2.2 (`finrank_eigenspace_realRightWalkMatrix_of_isNormalWeight`), Section 6.1 general binomial eigenvalue formula (`cayleyEigenvalue_binomialWeight_eq`), Section 6.2 Rockmore–Peter–Weyl eigenbases (`rockmorePeterWeylBasis`, `exists_real_eigenbasis_binomialWeight`) |
| `SymmetricGroupCrop.lean` | 3.1 | `fixedPointWeight`, Definition 3.2 (`crop`), Example 3.3, Lemma 3.4 (`crop_eq_zero_iff`), Proposition 3.5 (`crop_self_eq_standardCount_and_spechtChar_one`), Remark 3.6(i) (`crop_eq_card_skewStandardYoungTableau`) |
| `SymmetricGroupKostka.lean` | 3.1 | Remark 3.6(ii) bijection between skew SYTs and semistandard Young tableaux of hook content (`crop_eq_kostkaNumber`) |
| `SymmetricGroup.lean` | 3.1, 3.2 | Theorem 3.1 Murnaghan–Nakayama rule (`spechtChar_disjoint_cycle_mul`), Lemma 3.7 (`sum_character_fixedPointWeight_eq`), Lemma 3.8 (`sum_permEmbedLeft_character_spechtModuleℂ`), Theorem 3.9 (`cayleyEigenvalue_fixedPointWeight_binomial`, `symBinomialEigenvalue_bounds`), Remark 3.10, Remark 3.11 (`posSemidef_symBinomialLaplacian`), Corollary 3.12 (`finrank_ker_realRightWalkMatrix_fixedPointWeight`, `rank_realRightWalkMatrix_fixedPointWeight`) |
| `SymmetricGroupRSK.lean` | 3.2, 3.3 | Theorem 3.13 Schensted–RSK (`longestIncreasingSubseqLen_eq_rowLen_rsk`), Corollary 3.14, Corollary 3.15 (`rank_realRightWalkMatrix_fixedPointWeight_eq_card_hasIncreasingSubseq`), Section 3.3 distinct-index tensor subrepresentation (`distinctTensorSubrep`, `character_distinctTensorSubrep`) |
| `CyclicPower.lean` | 4, 4.1, 4.2 | `zeroCoordWeight`, `zeta`, `cyclicChar`, `zmodEquivDual`, Lemma 4.2 (`sum_erase_zero_cyclicChar`), `cyclicPowerChar`, `cyclicPowerEquivDual`, `cyclicPowerRep`, Lemma 4.3 (`sum_alternating_choose_mul_choose`), Lemma 4.4 (`sum_character_cyclicPowerRep_zeroCoordWeight_eq`), `card_zeroCoordWeight_eq` |
| `CyclicPowerSpectrum.lean` | 4.2 | Theorem 4.5 (`cayleyEigenvalue_zeroCoordWeight_binomial`, `cyclicPowerBinomialEigenvalue_bounds`), Remark 4.6, Remark 4.8 (`posSemidef_cyclicPowerBinomialLaplacian`), Corollary 4.9 (`spectrum_realRightWalkMatrix_zeroCoordWeight_of_lt`, `finrank_eigenspace_realRightWalkMatrix_zeroCoordWeight_zero`, `finrank_eigenspace_realRightWalkMatrix_zeroCoordWeight_of_lt`, `finrank_ker_realRightWalkMatrix_zeroCoordWeight`, `rank_realRightWalkMatrix_zeroCoordWeight`), $k = n$ boundary analysis (`spectrum_realRightWalkMatrix_zeroCoordWeight_self`) |
| `CyclicPowerRep.lean` | 4.3, Rmk 4.1 | Section 4.3 ordered tensor-power subrepresentation (`orderedCyclicTensorSubrep`, `character_orderedCyclicTensorSubrep`), Remark 4.1 extension to products $G_1 \times \dots \times G_n$ of finite groups of equal order $m$ (`prodIdentityWeight`, `prodPiRep`, `cayleyEigenvalue_prodIdentityWeight_binomial`) |
| `ParticleBox.lean` | 5, 5.2 | `restrictionMatrix`, `solutionSet`, Example 5.1, Definition 5.2 (`degeneracy`), Theorem 5.3 (`degeneracy_le_finrank_ker`, `degeneracy_eq_finrank_ker_of_interior_or_codimOneFacet`), Remark 5.4, Gram kernel/rank reduction, Section 5.2 random bijections & Corollary 5.7 (`rank_bijRestrictionMatrix_eq_card_hasIncreasingSubseq`, `degeneracy_perm_eq_of_interior_or_codimOneFacet`) |
| `ParticleBoxMaps.lean` | 5.1 | Section 5.1 random maps Gram identity (`transpose_mul_restrictionMatrix_zmod`), closed-form rank & da Costa et al. recurrence (`randomMapRank`, `daCostaRank_eq_randomMapRank`), Corollary 5.5 (`degeneracy_zmod_le`, `degeneracy_zmod_eq_of_interior_or_codimOneFacet`), Remark 5.6 singular-value connection |
| `FinalRemarks.lean` | 6.3, 6.4 | Section 6.3 spectral & transition-matrix nested kernels (`restrictionMatrix_eq_transition_mul`, `bijRestrictionMatrix_eq_transition_mul`), Example 6.1 ($\mathbb{Z}_4$ counterexample), Section 6.4 Definitions 6.2–6.3 (`IsCompatibleFamily`, `IsObservableFamily`), Remark 6.5 (`isCompatibleFamily_of_signedMeasure`), Example 6.4 compatible non-observable family (`isCompatibleFamily_ex64Family`, `not_isObservableFamily_ex64Family`) |
