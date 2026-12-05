# Formalization of *On the invariant subspace problem via universal Toeplitz operators on the Hardy space $H^{2}(\mathbb{D}^{2})$* (`arXiv:2309.03427`)

Lean 4 formalization under standard Lean axioms of the definitions, intermediate lemmas, propositions, examples, and main theorems of João Marcos R. do Carmo and Marcos S. Ferreira, *On the invariant subspace problem via universal Toeplitz operators on the Hardy space $H^{2}(\mathbb{D}^{2})$*.

## Formalization Notes

The notes below record mathematical statement discrepancies identified while formalizing João Marcos R. do Carmo and Marcos S. Ferreira, *On the invariant subspace problem via universal Toeplitz operators on the Hardy space $H^{2}(\mathbb{D}^{2})$* (`main.tex`, `arXiv:2309.03427`, submitted 2023-09-06). Each item cites the exact compiled source location, states the mathematical discrepancy, gives a compiling Lean counterexample on genuine Hardy-space carriers, and provides the sharp amended statement proved under standard Lean axioms.

### 1. Constant Unimodular Inner Functions in Section 3 (Example 7 and Proposition 8, `main.tex:192-209`)

- **Compiled source**: `main.tex`, Section 3, Example 7 (lines 192–194) and Proposition 8 (lines 200–209).
- **Note**: The source states that every inner function $\varphi \in H^\infty(\mathbb{D})$ is a translation generalized inner function and that $T_\varphi^*$ admits a universal scalar translation $T_\varphi^* + \lambda I$ on $H^2(\mathbb{D}^2)$. When $\varphi(z) \equiv c$ is a constant unimodular function ($|c| = 1$), $\varphi$ is inner in $H^\infty(\mathbb{D})$, yet $\varphi^*(z) - \varphi(z_0) = c - c = 0$ identically, so no $\delta > 0$ satisfies $|\varphi^*(z) - \varphi(z_0)| > \delta$. Moreover, for every $\lambda \in \mathbb{C}$, $T_c^* + \lambda I = (\overline{c} + \lambda) I$ is either $0$ or an invertible scalar multiple of the identity, neither of which is universal on an infinite-dimensional Hilbert space.
- **Compiling Lean counterexamples** (`Papers/arxiv-2309.03427/InvariantSubspaceCriteria.lean`):
  - `Papers.«arxiv-2309.03427».not_isTranslationGeneralizedInner_liftDiskHInfty_const`: for every $c \in \mathbb{C}$ with $\|c\| = 1$, the lifted constant inner symbol does not satisfy `PolydiscHInfty.IsTranslationGeneralizedInner`.
  - `Papers.«arxiv-2309.03427».not_isUniversal_adjoint_bidiskToeplitz_const_add_smul`: for every $c, \mu \in \mathbb{C}$, $T_c^* + \mu I$ is not universal on `BidiskHardySpace`.
- **Amended statements**: Restricting to non-constant inner functions (`IsNonconstantInnerMultiplier`, `Papers/arxiv-2309.03427/DiskInnerReducibility.lean`) makes the Maximum Modulus Principle yield $|\varphi(z_0)| < 1$ on $\mathbb{D}$ and the essential lower bound $|\varphi^*(t) - \varphi(z_0)| > (1 - |\varphi(z_0)|)/2 > 0$ almost everywhere (`ae_lt_norm_sub_diskFunction_of_isNonconstantInnerMultiplier`), proving both `isTranslationGeneralizedInner_liftDiskHInfty` and `exists_isUniversal_adjoint_bidiskToeplitz_sub_smul`.

### 2. Zero Slice Projection and 1-Dimensional Subspaces in Theorem 13 (`main.tex:273-278`)

- **Compiled source**: `main.tex`, Section 4, Theorem 13 (lines 273–278).
- **Note**: Theorem 13 states that if $M \subset H^2(\mathbb{D}^2)$ is a $T_\varphi^*$-invariant subspace and $\dim P_n(M) < \infty$ for some $n \in \mathbb{N}$, then $T_\varphi^*|_M$ has a nontrivial invariant subspace. Two degenerate cases satisfy $\dim P_n(M) < \infty$ without yielding a proper nonzero closed invariant subspace of $M$:
  1. $P_n(M) = \{0\}$ (so $\dim P_n(M) = 0 < \infty$), where $P_n(M)$ contains no nonzero eigenvector; for instance, on $M = H_1 = H^2(z) w$, $P_0(H_1) = \{0\}$ while $T_\varphi^*|_{H_1}$ is unitarily equivalent to $t_\varphi^*$ on $H^2(\mathbb{D})$.
  2. $\dim M \le 1$, where $M$ has no proper nonzero subspace at all (when $\dim M = 1$ and $P_n(M) \neq \{0\}$, the proof constructs the span of the generator, which equals all of $M$).
- **Compiling Lean counterexample** (`Papers/arxiv-2309.03427/InvariantSubspaceCriteria.lean`):
  - `Papers.«arxiv-2309.03427».bidiskSliceProj_zero_bidiskSliceSubspace_one_eq_bot`: proves `(bidiskSliceSubspace 1).map (bidiskSliceProj 0).toLinearMap = ⊥`.
- **Formalized statement**: Adding $P_n(M) \neq \{0\}$ and $1 < \operatorname{rank}_{\mathbb{C}}(M)$ makes the dichotomy in the proof—either a $1$-dimensional eigenspace $\mathbb{C} g \subsetneq M$ or the nonzero cyclic subspace $V_{T_\varphi^*, T_\varphi^* g - \lambda g} \subseteq \ker P_n \cap M \subsetneq M$—unconditionally valid (`Papers.«arxiv-2309.03427».exists_isProperNonzeroClosedInvariant_of_finrank_bidiskSliceProj_pos`).

### 3. 1-Dimensional $t_\varphi^*$-Invariant Subspaces in Theorem 14 (`main.tex:286-288`)

- **Compiled source**: `main.tex`, Section 4, Theorem 14 (lines 286–288).
- **Note**: Theorem 14 assumes that "$t_\varphi^*|_V$ has a [nontrivial] invariant subspace for all invariant subspaces $V \subset H^2(\mathbb{D})$". However, for every $\varphi \in H^\infty(\mathbb{D})$, the $1$-dimensional subspace $V_0 = \mathbb{C} e_0 \subset H^2(\mathbb{D})$ spanned by the constant function $e_0(z) = 1$ satisfies $t_\varphi^* e_0 = \overline{\varphi(0)} e_0$, so $V_0$ is a proper nonzero closed $t_\varphi^*$-invariant subspace of $H^2(\mathbb{D})$ whose restriction $t_\varphi^*|_{V_0}$ admits no proper nonzero closed invariant subspace.
- **Compiling Lean counterexamples** (`Papers/arxiv-2309.03427/DiskInnerReducibility.lean`):
  - `Papers.«arxiv-2309.03427».isProperNonzeroClosedInvariant_span_hardyBasis_zero`: proves that $\mathbb{C} e_0$ is a proper nonzero closed $t_\varphi^*$-invariant subspace for every $\varphi \in H^\infty(\mathbb{T})$.
  - `Papers.«arxiv-2309.03427».not_exists_isProperNonzeroClosedInvariant_restrict_span_hardyBasis_zero`: proves that $t_\varphi^*|_{\mathbb{C} e_0}$ admits no proper nonzero closed invariant subspace.
- **Formalized statement**: Restricting the 1D reducibility hypothesis to infinite-dimensional closed $t_\varphi^*$-invariant subspaces $V \subseteq H^2(\mathbb{D})$ (which holds unconditionally for $\varphi(z) = z$ by `exists_isProperNonzeroClosedInvariant_restrict_adjoint_hardyShift_of_not_finiteDimensional`) yields a proper nonzero closed invariant subspace of $T_\varphi^*|_M$ whenever $P_n(M)$ is closed and infinite-dimensional (`Papers.«arxiv-2309.03427».exists_isProperNonzeroClosedInvariant_of_isClosed_bidiskSliceProj`).

### 4. $\ell^2$ vs. $\ell^1$ Orbit Series Convergence and Properness in Lemma 15, Theorem 16, and Theorem 17 (`main.tex:301-342`)

- **Compiled source**: `main.tex`, Section 4, Lemma 15 (lines 301–315), Theorem 16 (lines 319–332), and Theorem 17 (lines 336–342).
- **Discrepancies**:
  1. Lemma 15 claims that $\|(T_\varphi^*)^i g\| \le \|g\|$ implies convergence of $\sum_{i=0}^\infty \beta_i (T_\varphi^*)^i g$ in $H^2(\mathbb{D}^2)$ for every $\beta = (\beta_i)_{i=0}^\infty \in \ell^2(\mathbb{C})$. In general, contraction orbit sums require $\beta \in \ell^1(\mathbb{C})$ rather than $\beta \in \ell^2(\mathbb{C})$: for $t_z^*$ on $H^2(\mathbb{D})$, taking $\beta_i = (i + 1)^{-3/4} \in \ell^2(\mathbb{N})$ (since $\sum_{i=0}^\infty (i + 1)^{-3/2} < \infty$) and $g = \sum_{m=0}^\infty (m + 1)^{-3/4} e_m \in H^2(\mathbb{D})$ gives a series $\sum_{i=0}^\infty \beta_i (t_z^*)^i g$ that fails to converge in $H^2(\mathbb{D})$: if it converged to $v \in H^2(\mathbb{D})$, its $k$-th Fourier coefficient $\langle e_k, v \rangle = \sum_{i=0}^\infty (i + 1)^{-3/4} (i + k + 1)^{-3/4}$ would be bounded below by the first $k + 1$ terms, each at least $2^{-3/4} (k + 1)^{-3/2}$, so $|\langle e_k, v \rangle|^2 \ge 2^{-3/2} (k + 1)^{-1}$, contradicting $\sum_{k=0}^\infty |\langle e_k, v \rangle|^2 < \infty$.
  2. In Theorem 16 and Theorem 17, $U \subset V_{t_\varphi^*, g}$ must be a *proper* closed $t_\varphi^*$-invariant subspace ($U \subsetneq V_{t_\varphi^*, g}$) so that $M \not\subseteq U \oplus H_n^\perp$ (otherwise taking $U = V_{t_\varphi^*, g}$ makes the hypothesis trivial), $M$ must satisfy $\dim M > 1$ (since $1$-dimensional invariant subspaces are minimal), and in Theorem 17 the inner function $\varphi$ must be non-constant so that $T_\varphi^*$ admits a universal scalar translation.
- **Compiling Lean counterexample** (`Papers/arxiv-2309.03427/DiskOrbitSeries.lean`):
  - `Papers.«arxiv-2309.03427».not_summable_diskDivergentSeq_adjoint_hardyShift_pow`: constructs `diskDivergentSeq` ($i \mapsto (i + 1)^{-3/4}$) in $\ell^2(\mathbb{N}; \mathbb{C})$ and `diskDivergentVec` ($m \mapsto (m + 1)^{-3/4}$) in `TauCeti.HardySpace` and proves that `fun i ↦ diskDivergentSeq i • (((TauCeti.hardyShift)†) ^ i) diskDivergentVec` is not summable in `TauCeti.HardySpace`.
- **Amended statements**: Defining `diskOrbitSeriesCLM` on $\ell^1(\mathbb{N}; \mathbb{C})$ (`Papers/arxiv-2309.03427/DiskOrbitSeries.lean`) yields `embedSlice_diskOrbitSeriesCLM_mem_bidiskSliceProj` (Lemma 15), `not_isMinimalInvariantSubspace_of_inter_diskOrbitSeriesCLM_ne_bot` (Theorem 16), and `hilbertSpaceISP_of_exists_nonconstantInnerMultiplier` (Theorem 17).

## Source & Attribution

- **Title**: *On the invariant subspace problem via universal Toeplitz operators on the Hardy space $H^{2}(\mathbb{D}^{2})$*
- **Author(s)**: João Marcos R. do Carmo, Marcos S. Ferreira
- **Copyright**: Copyright © 2023 João Marcos R. do Carmo, Marcos S. Ferreira (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2309.03427v1 (`arXiv:2309.03427v1`, submitted 2023-09-06); DOI: https://doi.org/10.1007/s00574-024-00386-8; Springer Mathematics Journals
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview and Mathematical Scope

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on canonical Hardy-space and Hilbert-space operator carriers (`TauCeti.HardySpace`, `PolydiscHardy 2 n`, `ContinuousLinearMap.IsUniversal`, `ContinuousLinearMap.InCaradusClass`, and `ContinuousLinearMap.HilbertSpaceISP`).

The formalization covers all definitions, propositions, lemmas, theorems, examples, and remarks in `main.tex` (`arXiv:2309.03427`), including:

1. **Rota universality, Caradus criterion, and 1D Toeplitz operators** (Section 1): equivalence of Rota universality with universality against nonzero operators, the Caradus criterion, Rota's infinite-multiplicity backward shift, the Cowen–Gallardo-Gutiérrez 1D Toeplitz universality criterion (instantiated unconditionally on atomic singular inner symbols), the Ferreira–Noor Caradus characterization on $H^2(\mathbb{D}^n)$ ($n > 1$), universality of backward coordinate shifts $T_{z_i}^*$, and the minimal-invariant-subspace equivalence for the Invariant Subspace Problem (`HilbertSpaceISP`).
2. **Bidisk Hardy space, Rudin's counterexample, and range-invariance equivalence** (Section 2): boundary and analytic polydisc Hardy spaces $H^2(\mathbb{T}^n) \simeq H^2(\mathbb{D}^n)$, radial $L^2$ convergence, polydisc Toeplitz operators, Rudin's closed invariant subspace $[z - w] \neq \varphi H^2(\mathbb{D}^2)$ for every inner $\varphi \in H^\infty(\mathbb{D}^2)$, and the equivalence between Caradus universality of $T_\varphi^*$ and proper nonzero closed $T_{z_i}$-invariance of $\varphi H^2(\mathbb{D}^2)$.
3. **Translation generalized inner functions and universal translations** (Section 3): definition of `PolydiscHInfty.IsTranslationGeneralizedInner`, universality of $T_\varphi^* - \overline{\varphi(z_0)} I$ for translation generalized inner functions on $H^2(\mathbb{D}^n)$ ($n > 1$), lifting of non-constant 1D inner multipliers to translation generalized inner functions on $\mathbb{D}^2$, existence of universal scalar translations of $T_\varphi^*$ for non-constant 1D inner symbols, and compiling counterexamples for constant unimodular symbols.
4. **Orthogonal slice decomposition and sufficient conditions for the ISP** (Section 4): the orthogonal slice decomposition $H^2(\mathbb{D}^2) = \bigoplus_{n=0}^\infty H_n$, reducing-subspace identities $T_\varphi(f w^n) = (t_\varphi f) w^n$ and $P_n T_\varphi^* = T_\varphi^* P_n$, invariance of $\overline{P_n(M)}$, slice-projection criteria for invariant subspaces of $T_\varphi^*|_M$ (finite-dimensional nonzero slices and closed infinite-dimensional slices), $\ell^1$ orbit series `diskOrbitSeriesCLM` (contrasted with an explicit $\ell^2$ divergence counterexample), non-minimality of $M$, and the sufficient condition for `ContinuousLinearMap.HilbertSpaceISP`.

Four statement discrepancies in the preprint (constant unimodular symbols in Section 3, Example 7 and Proposition 8; zero slice projections $P_n(M) = \{0\}$ in Theorem 13; $1$-dimensional $t_\varphi^*$-invariant subspaces in Theorem 14; and $\ell^2$ vs. $\ell^1$ orbit series convergence in Lemma 15 and Theorems 16–17) are documented with compiling Lean counterexamples and amended statements in `## Formalization Notes`.

## Module Guide

| File | Source Sections | Key Formalized Results |
|:--- |:--- |:--- |
| [`Papers/arxiv-2309.03427.lean`](Papers/arxiv_2309_03427/) | All sections | Umbrella re-export of all modules in `Papers.«arxiv-2309.03427»` |
| [`PolydiscHardySpace.lean`](Papers/arxiv_2309_03427/PolydiscHardySpace.lean) | Section 2.1 | `PolydiscHardySpace`, `BidiskHardySpace`, `polydiscReproducingKernel`, radial limits (`tendsto_radial_diskFunction_toLp`), `polydiscHardyEquivBoundary` |
| [`PolydiscToeplitz.lean`](Papers/arxiv_2309_03427/PolydiscToeplitz.lean) | Section 2.1 | `polydiscToeplitz`, `norm_polydiscToeplitz`, `adjoint_polydiscToeplitz`, `PolydiscHInfty`, `PolydiscHInfty.toMultiplierAlgEquiv`, `PolydiscHInfty.IsInner` |
| [`PolydiscHardyToeplitz.lean`](Papers/arxiv_2309_03427/PolydiscHardyToeplitz.lean) | Sections 1 (Theorem 4), 2.2 (Proposition 5) | `inCaradusClass_adjoint_polydiscToeplitz_iff`, `isUniversal_adjoint_coordToeplitz`, `inCaradusClass_adjoint_bidiskToeplitz_iff_isProperNonzeroClosedInvariant_range`, `rudinDiagSubspace`, `rudinDiagSubspace_ne_range_polydiscToeplitz_of_isInner` |
| [`UniversalCriteria.lean`](Papers/arxiv_2309_03427/UniversalCriteria.lean) | Sections 1 (Definition 1, Theorems 2–3), 2.2, 3 | `isUniversal_iff_forall_ne_zero`, `isUniversal_of_surjective_of_not_finiteDimensional_ker`, `kerRotaBackwardShiftEquiv`, `exists_pos_isUniversal_add_smul_id`, `isUniversal_adjoint_toeplitz_of_isUnit`, `isUniversal_adjoint_toeplitz_atomicSingularInner`, `not_isUniversal_adjoint_hardyShift` |
| [`DiskInnerReducibility.lean`](Papers/arxiv_2309_03427/DiskInnerReducibility.lean) | Sections 3 (Example 7, Proposition 8), 4 (Theorem 14) | `IsNonconstantInnerMultiplier`, `ae_lt_norm_sub_diskFunction_of_isNonconstantInnerMultiplier`, `exists_isProperNonzeroClosedInvariant_restrict_adjoint_hardyShift`, `not_exists_isProperNonzeroClosedInvariant_restrict_span_hardyBasis_zero` |
| [`DiskOrbitSeries.lean`](Papers/arxiv_2309_03427/DiskOrbitSeries.lean) | Section 4 (Lemma 15, Theorems 16–17) | `diskOrbitSeriesCLM`, `not_summable_diskDivergentSeq_adjoint_hardyShift_pow`, `exists_closedCyclicSubspace_adjoint_toeplitz_eq_top`, `diskOrbitSeriesCLM_mem_proper_invariant_eq_zero`, `dense_range_id_sub_adjoint_hardyShift` |
| [`BidiskSliceDecomposition.lean`](Papers/arxiv_2309_03427/BidiskSliceDecomposition.lean) | Sections 2.1, 4 (Proposition 9, Remark 10, Lemma 11) | `bidiskSliceSubspace`, `embedSlice`, `sliceCoord`, `bidiskSliceProj`, `hasSum_bidiskSliceProj`, `hasSum_norm_sq_bidiskSliceProj`, `bidiskToeplitz_liftDiskSymbol_embedSlice`, `adjoint_bidiskToeplitz_liftDiskSymbol_embedSlice`, `bidiskSliceProj_comp_adjoint_bidiskToeplitz_liftDiskSymbol` |
| [`InvariantSubspaceCriteria.lean`](Papers/arxiv_2309_03427/InvariantSubspaceCriteria.lean) | Sections 1, 3 (Definition 6, Proposition 8), 4 (Lemma 12, Theorems 13–14, Lemma 15, Theorems 16–17) | `isInvariantSubspaceProblem_iff_forall_minimal_finrank_eq_one`, `PolydiscHInfty.IsTranslationGeneralizedInner`, `exists_isUniversal_adjoint_bidiskToeplitz_sub_smul`, `exists_closedInvariant_dense_bidiskSliceProj`, `exists_isProperNonzeroClosedInvariant_of_finrank_bidiskSliceProj_pos`, `exists_isProperNonzeroClosedInvariant_of_isClosed_bidiskSliceProj`, `embedSlice_diskOrbitSeriesCLM_mem_bidiskSliceProj`, `not_isMinimalInvariantSubspace_of_inter_diskOrbitSeriesCLM_ne_bot`, `hilbertSpaceISP_of_exists_nonconstantInnerMultiplier` |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.«arxiv-2309.03427»'
lake exe axioms --module 'Papers.«arxiv-2309.03427»'
```
