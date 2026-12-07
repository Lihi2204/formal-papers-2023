# On the Distance from a Matrix to Nilpotents (`arXiv:2307.04463`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 (`v4.36.0`, `module` system) formalization of Michiya Mori's paper
*On the distance from a matrix to nilpotents* (*Linear Algebra Appl.*, 2023,
[arXiv:2307.04463](https://arxiv.org/abs/2307.04463)) from `main.tex`.

## Source & Attribution

- **Title**: *On the distance from a matrix to nilpotents*
- **Author(s)**: Michiya Mori
- **Copyright**: Copyright © 2023 Michiya Mori (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2307.04463 (`arXiv:2307.04463v1`); DOI: https://doi.org/10.1016/j.laa.2023.09.011; Linear Algebra and its Applications
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Layout

### `PaperLib` Prerequisites Added
- [`PaperLib.Analysis.NestAlgebra.FiniteChain`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/NestAlgebra/FiniteChain.lean):
  operator and matrix modulus product norm identities
  (`Matrix.l2_opNorm_cfcSqrt_conjTranspose_mul_self_mul_cfcSqrt`), Loewner projection and
  `Matrix.toEuclideanCLM` bridges, finite closed subspace and $*$-projection chains
  (`ClosedSubmodule.IsFiniteChain`, `StarProjection.IsFiniteProjChain`), and Power's finite-step
  Arveson distance formula (`ContinuousLinearMap.powNilpotentDist_eq_sInf_isFiniteProjChain`),
  building on upstream `PaperLib.Analysis.InnerProductSpace.ParrottCompletion`.

### `Papers.arxiv_2307_04463`
- [`Papers.arxiv_2307_04463.Basic`](Papers/arxiv_2307_04463/Basic.lean): `nilpotentDist`, metric/scaling/unitary
  invariance, Schur spectral-radius bound, `rankProjSet`, `IsProjChain`, matrix nilpotency
  characterizations, matrix Power--Arveson distance formula, `IsPosSubChain`,
  `IsOpPosSubChain`, and `projSupportedSet`.
- [`Papers.arxiv_2307_04463.MacDonald`](Papers/arxiv_2307_04463/MacDonald.lean): positive-subchain distance reductions
  (`nilpotentDist_eq_sInf_isPosSubChain`, `nilpotentDist_sqrt_mul_mul_sqrt`), rank-one scalar
  reduction, trigonometric minimax theorem (`sInf_sqrt_mul_one_sub_eq_inv_two_mul_cos`), and
  MacDonald's rank-one formula (`nilpotentDist_of_mem_rankProjSet_one`).
- [`Papers.arxiv_2307_04463.Main`](Papers/arxiv_2307_04463/Main.lean): Hilbert-space positive-subchain lower bound,
  projection-supported operator lower bound and Herrero's conjecture, projection-supported matrix
  lower bound and MacDonald's conjecture, and the rank-$m$ sharpening.
- [`Papers.arxiv_2307_04463.Corollaries`](Papers/arxiv_2307_04463/Corollaries.lean): unitary block-matrix equivalence,
  normal-matrix spectral criterion, Hilbert-space infimum distance corollary for $\dim H \ge n$, and
  intended-domain witnesses on $M_3(\mathbb{C})$ and $\ell^2(\mathbb{N}, \mathbb{C})$.

## Source Correspondence

All paper-specific Lean declarations below live in `namespace Papers.arxiv_2307_04463`.

| `main.tex` | Lean Declaration(s) |
|:--- |:--- |
| Lines 54--58 (`\nu`, Lipschitz, scaling) | `nilpotentDist`, `abs_nilpotentDist_sub_le`, `nilpotentDist_smul` |
| Line 60 (unitary invariance) | `nilpotentDist_conj_unitary` |
| Line 62 ($\nu(A) \le \rho(A)$) | `nilpotentDist_le_spectralRadius`, `ennreal_nilpotentDist_le_spectralRadius` |
| Line 68 ($\mathcal{P}_{n, m}$) | `rankProjSet`, `nonempty_rankProjSet` |
| Lines 70, 144, 150--157 (MacDonald 1995) | `isPosSubChain_of_mem_rankProjSet_one_iff`, `sInf_sqrt_mul_one_sub_eq_inv_two_mul_cos`, `nilpotentDist_of_mem_rankProjSet_one` |
| Lines 87--92 ($\Pi_n$, nilpotency, matrix Power--Arveson) | `IsProjChain`, `isNilpotent_iff_pow_eq_zero`, `isNilpotent_iff_exists_isProjChain_corner_eq_zero`, `nilpotentDist_eq_sInf_isProjChain` |
| Lines 94--96 | `Matrix.l2_opNorm_cfcSqrt_conjTranspose_mul_self_mul_cfcSqrt` (`PaperLib.Analysis.NestAlgebra.FiniteChain`), `l2_opNorm_mul_eq_cfcSqrt` |
| Lines 103--133 | `IsPosSubChain`, `nilpotentDist_eq_sInf_isPosSubChain` |
| Lines 136--142 | `nilpotentDist_sqrt_mul_mul_sqrt` |
| Lines 43, 70, 74, 146--148 (`\label{t1}`, MacDonald's conjecture) | `inv_two_mul_cos_le_nilpotentDist_of_exists_proj`, `nilpotentDist_le_nilpotentDist_of_exists_proj`, `inv_two_mul_cos_le_nilpotentDist`, `inv_two_mul_cos_le_nilpotentDist_of_isStarProjection` |
| Lines 181--182 (rank-$m$ sharpening) | `rank_eq_of_isStarProjection_mul_eq_of_le`, `inv_two_mul_cos_le_nilpotentDist_of_rank_eq`, `nilpotentDist_le_nilpotentDist_of_rank_eq` |
| Line 184 (block-matrix equivalence) | `exists_isStarProjection_mul_eq_iff_exists_unitary_fromBlocks` |
| Line 185 (normal-matrix criterion) | `exists_isStarProjection_mul_eq_of_isStarNormal`, `inv_two_mul_cos_le_nilpotentDist_of_isStarNormal` |
| Lines 189--193 (Hilbert Power--Arveson formula) | `ContinuousLinearMap.powNilpotentDist`, `ContinuousLinearMap.powNilpotentDist_eq_sInf_isFiniteProjChain` (`PaperLib.Analysis.NestAlgebra.FiniteChain`) |
| Lines 195--201 (Hilbert positive-subchain lemma) | `IsOpPosSubChain`, `sInf_isOpPosSubChain_le_powNilpotentDist` |
| Lines 44, 79--80, 203--208 (`\label{t2}`, Herrero's conjecture) | `projSupportedSet`, `inv_two_mul_cos_le_powNilpotentDist_of_mem_projSupportedSet`, `nilpotentDist_le_powNilpotentDist_of_mem_projSupportedSet`, `inv_two_mul_cos_le_powNilpotentDist_of_isStarProjection` |
| Lines 210--222 (Hilbert distance corollary) | `sInf_dist_projSupportedSet_pow_eq_nilpotentDist`, `sInf_powNilpotentDist_projSupportedSet_eq_nilpotentDist`, `sInf_dist_projSupportedSet_pow_eq_inv_two_mul_cos` |

## Intended-Domain Joint Non-Vacuity Witnesses

- `Papers.arxiv_2307_04463.exists_nonNormal_nonProjection_projSupported_fin_three` constructs
  an explicit non-normal, non-idempotent matrix in $M_3(\mathbb{C})$ supported by a rank-$2$
  orthogonal projection, verifying joint satisfiability of the matrix theorem and rank sharpening
  outside the normal/projection subclasses.
- `Papers.arxiv_2307_04463.exists_nonNormal_nonProjection_projSupported_lp_two_complex`
  constructs an explicit non-normal, non-idempotent operator in
  $\mathcal{X}(\ell^2(\mathbb{N}, \mathbb{C}))$ on the infinite-dimensional Hilbert space
  $\ell^2(\mathbb{N}, \mathbb{C})$ alongside exact attainment of the infimum
  $\delta = \frac{1}{2}\sec\frac{\pi}{n+2}$ via `natCast_le_rank_lp_two_complex`.

## Verification

```bash
lake build --no-ansi -q \
  PaperLib.Analysis.NestAlgebra.FiniteChain \
  'Papers.arxiv_2307_04463'
lake exe runLinter --no-build \
  PaperLib.Analysis.NestAlgebra.FiniteChain \
  'Papers.arxiv_2307_04463.Basic' \
  'Papers.arxiv_2307_04463.MacDonald' \
  'Papers.arxiv_2307_04463.Main' \
  'Papers.arxiv_2307_04463.Corollaries' \
  'Papers.arxiv_2307_04463'
lake exe module-system \
  PaperLib.Analysis.NestAlgebra.FiniteChain \
  'Papers.arxiv_2307_04463'
lake exe axioms --module 'Papers.arxiv_2307_04463'
lake exe axioms --module PaperLib.Analysis.NestAlgebra.FiniteChain
```
