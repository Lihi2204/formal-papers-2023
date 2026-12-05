# Global Hypoellipticity of $G$-Invariant Operators on Homogeneous Vector Bundles

Lean 4 formalization of **Duván Cardona** and **André Pedroso Kowacs**,
*Global hypoellipticity of $G$-invariant operators on homogeneous vector bundles*,
`arXiv:2310.17288v1` (2023).

All definitions, constructions, remarks, lemmas, theorems, corollaries, and examples from the
compiled source `main.tex` are formalized inside
`namespace Papers.arxiv_2310_17288` and verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`). For Theorem 3.2 (Eq. (3.6)), the
unrestricted fiberwise minimum $m_\xi(D)$ vanishes on globally hypoelliptic operators when
$K \ne \{e_G\}$ (see `## Formalization Notes`); we formalize a concrete counterexample
on $\mathbb{S}^2 = SU(2)/\mathbb{T}^1$, the sharp $K$-equivariant subspace repair
(`isGloballyHypoellipticSubspaceBundle_iff`, `isGloballyHypoellipticTauEquivariant_iff`), and the
unconstrained-column specialization (`isGloballyHypoellipticBundle_iff`).

## Formalization Notes

The notes below record mathematical discrepancies encountered while formalizing
Duván Cardona and André Pedroso Kowacs, *Global hypoellipticity of $G$-invariant operators on
homogeneous vector bundles*, `arXiv:2310.17288v1` (`main.tex`).

### 1. Theorem 3.2 (Eq. (3.6), `main.tex:502-561`, `main.tex:551-555`): Unrestricted vs. $K$-Equivariant Domain in the Minimum $m_\xi(D)$

- **Location in compiled source**: Section 3.1, Theorem 3.2
  (`main.tex:502-561`, Eq. (3.6) at `main.tex:551-555`, and proof at `main.tex:686-706`),
  compared with Section 2.0.4 Eq. (2.2) (`main.tex:378-380`), Corollary 3.1
  (`main.tex:572-584`, proof at `main.tex:721-725`), and Example 3.5
  (`main.tex:893-930`).
- **Statement in source**: For homogeneous vector bundles $E = G \times_\tau E_0 \to M = G/K$ and
  $F = G \times_\omega F_0 \to M = G/K$ over $M = G/K$, Eq. (3.6) defines
  $$m_\xi(D)^2 = \min\left\{\sum_{r=1}^{d_\omega}
    \left\|\sum_{i=1}^{d_\tau} \sigma_D(i, r, \xi) v(i, \xi)\right\|_2^2
    \;\middle|\; v(i, \xi) \in \mathbb{C}^{d_\xi},\, 1 \le i \le d_\tau,\,
    \sum_{i=1}^{d_\tau} \|v(i, \xi)\|_2^2 = 1\right\}$$
  taking the minimum over all unit vector tuples $(v(1, \xi), \dots, v(d_\tau, \xi)) \in
  (\mathbb{C}^{d_\xi})^{d_\tau}$, and Theorem 3.2 asserts that $D$ is globally hypoelliptic if and
  only if $m_\xi(D) \ge C \langle \xi \rangle^k$ for all but finitely many $[\xi] \in \widehat{G}(E)$.
- **Mathematical analysis**:
  By Eq. (2.2) (`main.tex:379`) and Remark 2.1 (`main.tex:382-388`), sections and
  distributions on $E = G \times_\tau E_0 \to M = G/K$ correspond via $\chi_\tau$ to right
  $K$-equivariant functions/distributions satisfying $f(g k) = \tau(k)^{-1} f(g)$ for all $k \in K$.
  When $K$ acts non-trivially on $[\xi] \in \widehat{G}(E)$, the Fourier coefficients
  $\widehat{\chi_\tau u}(i, \xi)$ of $u \in \mathcal{D}'(E)$ have non-zero entries only in the
  $K$-equivariant active column subspace $V_\xi \subseteq \mathbb{C}^{d_\tau \times d_\xi}$
  (`tauEquivariantSubspace` in `Papers/arxiv_2310_17288/HomogeneousVectorBundles.lean`, verified by
  `colVec_vectorFourierCoeff_mem_tauEquivariantSubspace`), and the lifted operator symbol
  $\sigma_D(i, r, \xi)$ vanishes on the complementary columns. Indeed, in the proof of
  Corollary 3.1 (`main.tex:721-722`, where $E = F = G \times_{\widehat{1}} \mathbb{C}$ is the
  trivial line bundle over $M = G/K$ with $d_\tau = d_\omega = 1$), the authors explicitly note
  that for $u \in \mathcal{D}'(M)$, $\widehat{\dot{u}}(\xi)$ has only its first $d_\xi^K$ rows
  possibly non-zero and the lifted symbol $\sigma_{\tilde{D}}(\xi)$ has only its first $d_\xi^K$
  columns possibly non-zero (as illustrated in Example 3.5, `main.tex:922`, where for the globally
  hypoelliptic Laplacian $\Delta_{\mathbb{S}^2}$ on $M = \mathbb{S}^2 = SU(2)/\mathbb{T}^1$,
  $\sigma_{\tilde{\Delta}_{\mathbb{S}^2}}(\ell) =
  \mathrm{diag}(0, \dots, 0, \ell^2 + \ell, 0, \dots, 0) \in \mathbb{C}^{(2\ell+1) \times (2\ell+1)}$
  has $d_\ell^K = 1 < 2\ell + 1 = d_\ell$ for all $\ell \ge 1$).
  Consequently, whenever $0 < d_\xi^K < d_\xi$ for infinitely many $[\xi] \in \widehat{G}(E)$, any
  globally hypoelliptic operator on $E$ whose lifted symbol vanishes outside the $d_\xi^K$ active
  columns has non-trivial kernel in $(\mathbb{C}^{d_\xi})^{d_\tau}$, so its unrestricted minimum
  $m_\xi(D)$ in Eq. (3.6) equals $0$ for infinitely many $[\xi] \in \widehat{G}(E)$.
- **Formalized counterexample and adjusted formulation**:
  - In `Papers/arxiv_2310_17288/HomogeneousVectorBundles.lean`, `tauEquivariantSubspace` defines
    the exact $K$-equivariant Fourier column subspace $V_\xi \subseteq \mathbb{C}^{d_\tau \times d_\xi}$,
    and `colVec_vectorFourierCoeff_mem_tauEquivariantSubspace` proves that every column of the
    Fourier coefficient matrix of a continuous $\tau$-equivariant function lies in $V_\xi$.
  - In `Papers/arxiv_2310_17288/HomogeneousHypoellipticity.lean`, the sharp amended Theorem 3.2
    is proved as `isGloballyHypoellipticSubspaceBundle_iff` (for any family of active column
    subspaces $V_\xi$, with minimum singular value `subspaceBundleSymbolMin` restricted to $V_\xi$)
    and specialized to homogeneous vector bundles as `isGloballyHypoellipticTauEquivariant_iff`.
    Both the unconstrained-column Theorem 3.2 (`isGloballyHypoellipticBundle_iff`, where
    $V_\xi = \mathbb{C}^{d_\tau \times d_\xi}$ on $\widehat{G}(E)$) and Corollary 3.1
    (`isGloballyHypoellipticHomogeneous_iff`, where $d_\tau = d_\omega = 1$ and
    $V_\xi = \mathrm{firstRowsSubspace}\;d_\xi\;d_\xi^K$ on $\widehat{M}$) are deduced directly
    as corollaries of `isGloballyHypoellipticSubspaceBundle_iff`.
  - In `Papers/arxiv_2310_17288/ExamplesSU2.lean`, `bundleSymbolMin_sphereLaplacian_eq_zero` and
    `theorem_3_2_unrestricted_min_counterexample` verify on the canonical $SU(2)$ representation
    skeleton `TauCeti.SU2.su2IrrepModel` that the sphere Laplacian $\Delta_{\mathbb{S}^2}$ on
    $M = \mathbb{S}^2 = SU(2)/\mathbb{T}^1$ (viewed as sections of the trivial bundle
    $E = SU(2) \times_{\widehat{1}} \mathbb{C}$, $d_\tau = d_\omega = 1$) is globally hypoelliptic
    (`isGloballyHypoellipticHomogeneous_sphereLaplacian`), while its unrestricted minimum
    `bundleSymbolMin (fun _ _ : Fin 1 ↦ sphereLaplacianSymbol) (2 * ℓ)` in Eq. (3.6) vanishes
    for all $\ell \ge 1$. The row-restricted block symbol `restrictedBundleSymbolBlockMatrix` and
    minimum singular value `restrictedBundleSymbolMin` (`restrictedBundleSymbolMin_one_eq_upperLeftBlock`)
    further show that restricting Eq. (3.6) to the $d_\xi^K$ active rows/columns recovers
    the Corollary 3.1 quantity $\lambda_{\min}[[\sigma_{\tilde{D}}(\xi)]_{d_\xi \times d_\xi^K}]$.

## Source & Attribution

- **Title**: *Global hypoellipticity of $G$-invariant operators on homogeneous vector bundles*
- **Author(s)**: Duván Cardona, André Pedroso Kowacs
- **Copyright**: Copyright © 2023 Duván Cardona, André Pedroso Kowacs (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2310.17288 (`arXiv:2310.17288v1`); arXiv math.AP (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

- `Papers/arxiv_2310_17288/Defs.lean`:
  - Rectangular Hilbert–Schmidt norm (`rectHilbertSchmidtNormSq`, `rectHilbertSchmidtNorm`), bridge to `TauCeti.matrixHilbertSchmidtNorm` on square matrices and $\mathrm{Re}\,\mathrm{Tr}(A^* A)$ (`rectHilbertSchmidtNormSq_eq_re_trace_conjTranspose_mul`), Euclidean column vectors (`colVec`), and single-column test matrices (`singleColMatrix`).
  - Smallest singular value $\lambda_{\min}[A] \ge 0$ (`smallestSingularValue`), unit right singular vector attainment (`exists_unit_eigenvector_smallestSingularValue`), variational characterization (`le_smallestSingularValue_iff`), diagonal and single-column formulas (`le_smallestSingularValue_diagonal_iff`, `smallestSingularValue_diagonal_eq_zero_of_eq_zero`, `smallestSingularValue_singleCol_eq_sqrt_sum`), and **Lemma 3.1** (`smallestSingularValue_mul_rectHilbertSchmidtNorm_le`, `smallestSingularValue_mul_matrixHilbertSchmidtNorm_le`).
  - Section 2.0.1–2.0.2 & Section 3 group Fourier transform and quantisation on compact Lie groups (`repMatrix`, `groupFourierMatrix`, `quantisationG`, `fourierInversionG`, `quantisationG_leftInvariant`, `fourierMultiplierG`), Sobolev spaces $H^s(G)$ (`InSobolevG`, `sobolevNormSqG`, `sobolevNormG`), distributions $\mathcal{D}'(G) = \bigcup_{s \in \mathbb{R}} H^s(G)$ (`IsDistributionG`), smooth functions $C^\infty(G) = \bigcap_{s \in \mathbb{R}} H^s(G)$ (`IsSmoothG`, `eqSobolevEmbed_sets`), Weyl eigenvalue counting convergence (`HasWeylCountingBound`), and global hypoellipticity (`IsGloballyHypoellipticG`).
- `Papers/arxiv_2310_17288/CompactLieGroup.lean`:
  - **Theorem 3.1** (`isGloballyHypoellipticG_of_cofinite_lower_bound`, `cofinite_lower_bound_of_isGloballyHypoellipticG`, `isGloballyHypoellipticG_iff`): a left-invariant Fourier multiplier $D$ on a compact Lie group $G$ is globally hypoelliptic if and only if $\lambda_{\min}[\sigma_D(\xi)] \ge C \langle \xi \rangle^k$ for some $C > 0$, $k \in \mathbb{R}$, and all but finitely many $[\xi] \in \widehat{G}$.
  - **Example 3.1** (`isGloballyHypoellipticG_diagonal_iff`): diagonal symbol specialization $|\sigma_D(\xi)_{jj}| \ge C \langle \xi \rangle^k$.
  - **Example 3.3** (`isGloballyHypoellipticG_fractionalSubLaplacian`): global hypoellipticity of $(\mathrm{Id} - \mathcal{L})^{s/2}$ for all $s \in \mathbb{R}$ for a step-$\kappa$ Hörmander sub-Laplacian $\mathcal{L}$ satisfying the Garetto–Ruzhansky spectral bounds.
  - **Example 3.4** (`smallestSingularValue_ge_sqrt_of_sq_subelliptic_estimate`, `isGloballyHypoellipticG_of_sq_subelliptic_estimate`, `smallestSingularValue_ge_of_subelliptic_estimate`, `isGloballyHypoellipticG_of_subelliptic_estimate`): pointwise lower bound $\lambda_{\min}[\sigma_{\mathcal{L}}(\xi)] \ge \sqrt{C^{-1} \langle \xi \rangle^{2/r} - 1}$ and global hypoellipticity from the subelliptic Sobolev estimate in Eq. (3.12).
- `Papers/arxiv_2310_17288/HomogeneousVectorBundles.lean`:
  - Section 2.0.3–2.0.5 homogeneous vector bundle quotient $G \times_\tau E_0 = (G \times E_0)/K$ (`HomogeneousBundle`, `HomogeneousBundle.proj`, `HomogeneousBundle.instMulAction`), sections $\Gamma(E)$ (`BundleSection`), $\tau$-equivariant functions $C(G, E_0)^\tau$ (`IsTauEquivariant`, `TauEquivariantFun`), **Remark 2.1** (`chiTauEquiv`, `chiTauEquiv_smul`), $G$-invariant operators and **Remark 2.2** (`IsGInvariantSectionOp`, `inducedEquivariantOp`, `isGInvariantSectionOp_iff_commutes_leftTranslation`), vector and bundle quantisation formulas (2.6)–(2.7) (`vectorQuantisationTarget`, `bundleQuantisation`, `bundleQuantisation_eq_chiTauEquiv_symm`), **Remark 2.3** (`changeOfBasis_symbol_eq`), and the $K$-equivariant Fourier column subspace (`vectorFourierCoeff`, `repBasisMatrix`, `tauEquivariantSubspace`, `colVec_vectorFourierCoeff_mem_tauEquivariantSubspace`).
- `Papers/arxiv_2310_17288/HomogeneousHypoellipticity.lean`:
  - Section 3 bundle Sobolev spaces and norms (`sobolevTermBundle`, `InSobolevBundle`, `sobolevNormSqBundle`, `IsDistributionBundle`, `IsSmoothBundle`, `eqSobolevEmbedVect_sets`), **Remark 3.1** and Eq. (3.4) (`sobolevNormSqBundle_eq_tsum_active`), block matrix symbol and minimum singular value $m_\xi(D)$ (`fourierMultiplierBundle`, `bundleSymbolBlockMatrix`, `bundleSymbolMin`, `exists_unit_tuple_bundleSymbolMin`, `sq_bundleSymbolMin_mul_sum_hs_le`), **sharp amended Theorem 3.2** (`subspaceBundleSymbolLin`, `subspaceBundleSymbolMin`, `HasColumnsInSubspace`, `IsGloballyHypoellipticSubspaceBundle`, `isGloballyHypoellipticSubspaceBundle_iff`, `isGloballyHypoellipticTauEquivariant_iff`), and unconstrained-column **Theorem 3.2** (`isGloballyHypoellipticBundle_iff`).
  - Upper-left block $[A]_{d_\xi \times d_\xi^K}$ (`upperLeftBlock`), row-supported distributions on $M = G/K$ (`IsFirstRowsSupported`, `firstRowsSubspace`, `sq_smallestSingularValue_upperLeftBlock_mul_hs_le`), **Corollary 3.1** (`isGloballyHypoellipticHomogeneous_iff`, deduced directly from `isGloballyHypoellipticSubspaceBundle_iff`), and **Remark 3.2** (`inSobolevBundle_one_iff_inSobolevG`, `isGloballyHypoellipticBundle_one_iff_isGloballyHypoellipticG`).
- `Papers/arxiv_2310_17288/ExamplesSU2.lean`:
  - Concrete $SU(2)$ instantiation on `TauCeti.SU2.su2IrrepModel`, Casimir eigenvalue $\nu_n = n(n+2)$, and Weyl counting formula on $SU(2)$ with $\dim(SU(2)) = 3$ (`hasWeylCountingBound_su2`).
  - **Example 3.2** (`su2PerturbedNeutralSymbol`, `IsHalfInt`, `infinite_smallestSingularValue_eq_zero_of_isHalfInt`, `not_isGloballyHypoellipticG_su2PerturbedNeutral_of_isHalfInt`, `exists_pos_lower_bound_su2PerturbedNeutral_of_not_isHalfInt`, `isGloballyHypoellipticG_su2PerturbedNeutral_of_not_isHalfInt`, `isGloballyHypoellipticG_su2PerturbedNeutral_iff`): complete global hypoellipticity characterization of $\partial_0 + c$ on $SU(2)$ ($c \notin \frac{1}{2}\mathbb{Z}$).
  - **Example 3.5** (`sphereActiveDual`, `sphereKInvariantDim`, `middleColMatrix`, `smallestSingularValue_middleColMatrix`, `isGloballyHypoellipticSphere_iff`, `sphereLaplacianEigenvalue`, `sphereLaplacian_lower_bound`, `sphereLaplacianMiddleSymbol`, `sphereLaplacianSymbol`, `isGloballyHypoellipticHomogeneous_sphereLaplacian`): global hypoellipticity criterion on $M = \mathbb{S}^2 = SU(2)/\mathbb{T}^1$ and application to the sphere Laplacian $\Delta_{\mathbb{S}^2}$.
  - Theorem 3.2 unrestricted-minimum counterexample on $\mathbb{S}^2$ and row-restricted unification (`bundleSymbolMin_sphereLaplacian_eq_zero`, `theorem_3_2_unrestricted_min_counterexample`, `restrictedBundleSymbolBlockMatrix`, `restrictedBundleSymbolMin`, `restrictedBundleSymbolMin_one_eq_upperLeftBlock`; see `## Formalization Notes`).
