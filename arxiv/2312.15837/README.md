# A Data Driven Koopman–Schur Decomposition for Computational Analysis of Nonlinear Dynamics

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Zlatko Drmač** and **Igor Mezić**, *"A Data Driven Koopman–Schur
Decomposition for Computational Analysis of Nonlinear Dynamics"*, `arXiv:2312.15837v2` (2023; DOI:
https://doi.org/10.1137/24m1672584, *SIAM Journal on Scientific Computing*), proved under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *A Data Driven Koopman–Schur Decomposition for Computational Analysis of Nonlinear Dynamics*
- **Author(s)**: Zlatko Drmač, Igor Mezić
- **Copyright**: Copyright © 2023 Zlatko Drmač, Igor Mezić (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2312.15837 (`arXiv:2312.15837v2`, 2023); DOI: https://doi.org/10.1137/24m1672584; *SIAM Journal on Scientific Computing*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` and `formalization.yaml` files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

Every mathematical definition, lemma, proposition, theorem, corollary, remark, and algorithm in
Sections 1–5 of `arXiv:2312.15837v2` (`KSD.tex`) is formalized inside
`namespace Papers.arxiv_2312_15837` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with zero additional axioms or external megatheorems. In particular, Dunford bounded
Borel resolutions of the identity, the Wermer–Mackey similarity theorem (1954), Pólya's
triangle-filling curve (1913), and Rogers's infinite-dimensional Schur triangularization theorem
(1990) are proved from scratch in `PaperLib/Analysis/Spectral/SpectralOperator/`, alongside
weighted Khatri–Rao Frobenius least-squares theory in `PaperLib/Analysis/Matrix/KhatriRao.lean`
and real quasi-upper-triangular Schur decompositions in
`PaperLib/Analysis/Matrix/QuasiTriangularSchur.lean`.

In Section 5 ("Numerical evaluation"), the positive semidefiniteness of the linear and Gaussian RBF
Mercer kernels ($k_1, k_2$) and the Schur trajectory consistency residual are formalized; the
floating-point MATLAB benchmark plots on cylinder wake and Kolmogorov vorticity data and concluding
remarks (Section 6) are empirical/narrative discussions without theorem statements. Statement
clarifications and implicit operator-class hypotheses in Section 1, Section 3.2, and Corollary 2 are
documented with compiling counterexamples and sharp repaired statements under
[Formalization Notes](#formalization-notes) below.

## Section-to-Module Mapping

| Paper Section | Module | Mathematical Content |
| :--- | :--- | :--- |
| **Section 1** | `Papers/arxiv_2312_15837/IntroFiniteSchur.lean` | Exact-linear DMD Rayleigh quotients, Ritz/partial-Schur lifting, spatio-temporal propagation, $2 \times 2$ defective Jordan perturbations and eigenvector ill-conditioning, van der Sluis optimal-scaling bound, linear Koopman generalized eigenfunctions, ordered unitary Schur form (Theorem 1), normal-plus-nilpotent decomposition, invariant flags, Loewner-monotone projectors (Remark 1), and adjoint/transpose Schur forms via anti-diagonal reversal (Remark 2). |
| **Section 2** | `Papers/arxiv_2312_15837/KoopmanOperatorSchur.lean` | Koopman composition operators on invariant observable spaces, Dunford scalar-type and spectral operators with Gelfand root-test quasinilpotence (Definition 1), Rogers's Schur triangularization along a countable separating projection nest (Theorem 2), unitary $L^2(\mu)$ attractor Koopman groups, $\mu$-orthogonal continuous off-attractor observable invariance (Lemma 1), the Modulated Fock Space, Koopman–Schur decomposition $U = N + Q_1$ (Theorem 3), and an infinite-dimensional non-normal witness on $\mathbb{T}^1 \times [-1, 1]$. |
| **Sections 3.1, 3.3–3.6** | `Papers/arxiv_2312_15837/ExtendedDMD.lean` | Empirical least-squares EDMD compression $U_N = \Psi_x^\dagger \Psi_y$ and orthogonal residual, nullspace removal and economy-SVD Rayleigh quotient $\widehat{U} = V^* U_N V$, feature Gram matrices $C_{xx}, C_{yx}$ and the kernel trick, condition-number squaring $\kappa_2(\Psi_x \Psi_x^*) = \kappa_2(\Psi_x)^2$, transpose duality $A_n = U_N^T$ with DMD, pointwise/kernel eigenfunction evaluation, and Schmid DMD mode reconstruction. |
| **Section 3.2** | `Papers/arxiv_2312_15837/SpectralConvergence.lean`, `Papers/arxiv_2312_15837/SpectralConvergenceCounterexamples.lean` | Strong operator and strong resolvent convergence (Definitions 2–3), Galerkin resolvent convergence for compact and finite-rank Kato operators and exterior spectral parameters (Lemma 2), unit-disk compression stability for contractions, normal unit-disk operators, and unitaries (Lemma 3), strong $C^\infty$/Borel functional calculus convergence (Proposition 1), spectral inclusivity (Theorem 4), and Hilbert-space counterexamples on $\mathbb{C}^2$, $\ell^2(\mathbb{N})$, $\ell^2(\mathbb{Z})$, and $\ell^2(\mathbb{N} \times \mathbb{Z})$. |
| **Sections 4.0–4.4** | `Papers/arxiv_2312_15837/KoopmanSchurCore.lean` | Defective Jordan eigenvector rank collapse, partial unitary Schur intertwining $U_N Z = Z T$, orthonormal Koopman Schur functions and nested flag residuals, Gram–Schmidt re-orthogonalization, ordered unitary Schur eigenvalue reordering, kernel evaluation and economy-SVD snapshot tabulation $\zeta_x = W \Sigma Q$, least-squares observable and snapshot representations (Propositions 2–3), and the KS-SSMD algorithm (Algorithm 1). |
| **Sections 4.4.1–4.4.2, 4.5, 4.6, 5** | `Papers/arxiv_2312_15837/ModeSubsetAndForecasting.lean` | Weighted Khatri–Rao Frobenius least-squares mode-subset optimization (Theorem 5, Corollaries 1–2, and accompanying remarks), arbitrary subset Schur reordering, multi-step Koopman–Schur forecasting $T^k$ and trajectory consistency, real quasi-triangular KS-SSMD over $\mathbb{R}$, Mercer positive semidefiniteness of linear and Gaussian RBF kernels, Schur consistency residuals, and a joint defective Jordan-block pipeline witness. |

## Supporting `PaperLib` Modules

- `PaperLib/Analysis/Matrix/KhatriRao.lean`: Economy singular value decompositions, Moore–Penrose pseudoinverses, column-wise Khatri–Rao products, Hadamard Gram identities, and weighted Frobenius least-squares optimization.
- `PaperLib/Analysis/Matrix/QuasiTriangularSchur.lean`: Real $1 \times 1$ and $2 \times 2$ block quasi-upper-triangular orthogonal Schur decomposition over $\mathbb{R}$ via complexification and $2 \times 2$ real invariant-plane extraction.
- `PaperLib/Analysis/Spectral/SpectralOperator/Defs.lean`: Dunford bounded Borel resolutions of the identity, the Wermer–Mackey similarity theorem, Dunford bounded Borel integration, scalar-type and Dunford spectral operators, and completed Hilbert tensor product closure.
- `PaperLib/Analysis/Spectral/SpectralOperator/PolyaCurve.lean`: Pólya's continuous right-isosceles triangle-filling curve on $[0, 1]$, $1/\sqrt{2}$ dyadic Hölder bounds, and disjoint Borel slice partitions of closed disks in $\mathbb{C}$.
- `PaperLib/Analysis/Spectral/SpectralOperator/RogersTriangular.lean`: Rogers's infinite-dimensional Schur triangularization theorem on complex Hilbert spaces and non-spectrality of the unilateral shift on $\ell^2(\mathbb{N})$.

## Formalization Notes

Three minor source-statement clarifications and implicit operator-class hypotheses in
`KSD.tex` (`arXiv:2312.15837v2`) are documented below with compiling
counterexamples on canonical carriers and sharp repaired theorems proved under standard Lean axioms:

### 1. Strict Inequality vs. Equality in the $2 \times 2$ Perturbed Jordan Spectral Condition Number

- **Compiled source location**: Section 1 ("A quandary about the eigenvectors"),
  `KSD.tex:105–112` (`arXiv:2312.15837v2`).
- **Source statement**: For $\epsilon > 0$ small and
  $$\widetilde{G} = \begin{pmatrix} 1 & 1 \\ \sqrt{\epsilon} & -\sqrt{\epsilon} \end{pmatrix}, \qquad \widetilde{G}^{-1} = \frac{1}{2} \begin{pmatrix} 1 & 1/\sqrt{\epsilon} \\ 1 & -1/\sqrt{\epsilon} \end{pmatrix},$$
  line 112 writes the strict inequality $\|\widetilde{G}\|_2 \|\widetilde{G}^{-1}\|_2 > 1/\sqrt{\epsilon}$.
- **Mathematical note**: Because $\widetilde{G}^* \widetilde{G} = \mathrm{diag}(2, 2\epsilon)$, its
  singular values are $\sqrt{2}$ and $\sqrt{2\epsilon}$. In the regime $0 < \epsilon \le 1$ of a
  small perturbation, $\|\widetilde{G}\|_2 = \sqrt{2}$ and
  $\|\widetilde{G}^{-1}\|_2 = 1/\sqrt{2\epsilon}$, so the spectral 2-norm condition number satisfies
  the exact identity
  $$\|\widetilde{G}\|_2 \|\widetilde{G}^{-1}\|_2 = \max\!\left(\frac{1}{\sqrt{\epsilon}}, \sqrt{\epsilon}\right) = \frac{1}{\sqrt{\epsilon}}$$
  rather than strict inequality (which holds for $\epsilon > 1$). By contrast, the Frobenius
  condition number satisfies $\|\widetilde{G}\|_F \|\widetilde{G}^{-1}\|_F = (1 + \epsilon)/\sqrt{\epsilon} > 1/\sqrt{\epsilon}$
  for all $\epsilon > 0$, and van der Sluis's optimal column-scaling lower bound gives strict
  inequality $\|\widetilde{G} D\|_2 \|(\widetilde{G} D)^{-1}\|_2 > 1/\sqrt{2\epsilon}$ for every
  invertible diagonal scaling $D$.
- **Lean counterexample**: `Papers.arxiv_2312_15837.norm_toEuclideanCLM_perturbedEigenmatrix_mul_inv_quarter`
  in `Papers/arxiv_2312_15837/IntroFiniteSchur.lean` proves at $\epsilon = 1/4 > 0$ that
  $\|\widetilde{G}\|_2 \|\widetilde{G}^{-1}\|_2 = 2 = 1/\sqrt{1/4}$, refuting strict inequality in
  the operator 2-norm.
- **Sharp formalized statements**:
  - `Papers.arxiv_2312_15837.norm_toEuclideanCLM_perturbedEigenmatrix_mul_inv` and
    `Papers.arxiv_2312_15837.spectralCondNum_perturbedEigenmatrix_eq`: exact formula
    $\|\widetilde{G}\|_2 \|\widetilde{G}^{-1}\|_2 = \max(1/\sqrt{\epsilon}, \sqrt{\epsilon})$ for
    all $\epsilon > 0$ (hence $= 1/\sqrt{\epsilon}$ for $0 < \epsilon \le 1$).
  - `Papers.arxiv_2312_15837.frobenius_cond_perturbedEigenmatrix_gt`: strict Frobenius inequality
    $\|\widetilde{G}\|_F \|\widetilde{G}^{-1}\|_F > 1/\sqrt{\epsilon}$ for all $\epsilon > 0$.
  - `Papers.arxiv_2312_15837.van_der_sluis_perturbedEigenmatrix_scaling_gt`: strict column-scaling
    lower bound $\|\widetilde{G} D\|_2 \|(\widetilde{G} D)^{-1}\|_2 = \sqrt{(1+\epsilon)/\epsilon + \epsilon/(1+\epsilon)} / \sqrt{2} > 1/\sqrt{2\epsilon}$
    for every nonvanishing diagonal scaling $D$.

### 2. Implicit Operator-Class Hypotheses in Section 3.2 (Galerkin Resolvent and Spectral Convergence)

Section 3.2 (`KSD.tex:349–404` in `arXiv:2312.15837v2`) summarizes infinite-dimensional Galerkin
convergence of $\mathbb{U}_N = P_N \mathbb{U} P_N$ when orthogonal projections $P_N \to I$ strongly
on a Hilbert space $\mathcal{H}$. Four steps in this summary rely on additional operator-class
hypotheses beyond strong convergence $P_N \to I$:

#### 2a. Definition 3 (`KSD.tex:358–363`): Single-Point vs. All-Point Strong Resolvent Convergence

- **Source statement**: Definition 3 defines strong resolvent convergence as strong convergence
  $R_{A_n}(\lambda) \to R_A(\lambda)$ *"for any - and thus every - $\lambda \in \Gamma$"*, where
  $\Gamma = \mathbb{C} \setminus (\sigma(A) \cup \bigcup_n \sigma(A_n))$ is the common resolvent set.
- **Mathematical note**: For general bounded operators (as opposed to self-adjoint or unitary
  families at non-real or exterior spectral parameters where resolvent norms are uniformly bounded
  by $1/\mathrm{dist}(\lambda, \sigma)$), strong convergence of $(A_n - \lambda_0 I)^{-1}$ at one
  point $\lambda_0 \in \Gamma$ propagates to all of $\Gamma$ only when $\|R_{A_n}(\lambda)\|$ is
  locally uniformly bounded; without uniform resolvent bounds, resolvent norms can blow up at
  another point of $\Gamma$.
- **Lean counterexample**: `Papers.arxiv_2312_15837.singlePointResolventSeq` in
  `Papers/arxiv_2312_15837/SpectralConvergenceCounterexamples.lean` constructs bounded operators on
  $\ell^2(\mathbb{N})$ such that both $0$ and $-1$ belong to $\Gamma$
  (`zero_mem_commonResolventSet_singlePointResolventSeq`,
  `neg_one_mem_commonResolventSet_singlePointResolventSeq`), $R_{A_n}(0) \to R_A(0)$ strongly
  (`convergesStrongly_opResolvent_zero_singlePointResolventSeq`), yet
  $\|R_{A_n}(-1) e_0\| \to \infty$ (`tendsto_norm_opResolvent_neg_one_singlePointResolventSeq`) and
  strong resolvent convergence on $\Gamma$ fails
  (`not_convergesStronglyResolvent_singlePointResolventSeq`).
- **Sharp formalized definition**: `Papers.arxiv_2312_15837.ConvergesStronglyResolvent` in
  `Papers/arxiv_2312_15837/SpectralConvergence.lean` quantifies over all $\lambda \in \Gamma$.

#### 2b. Lemma 2 (`KSD.tex:366–383`): Kato Spectral Expansion and Galerkin Resolvent Convergence

- **Source statement**: Lemma 2 states that if $\mathbb{U} = \sum_j (\lambda_j P_j^s + D_j)$ with
  $D_j$ quasinilpotent and finite algebraic multiplicities $m_j$, then the Galerkin compressions
  $\mathbb{U}_N = P_N \mathbb{U} P_N$ converge to $\mathbb{U}$ in the strong resolvent sense, writing
  $R_{\mathbb{U}_N}(\lambda)$ term-by-term from $\mathbb{U}_N = \sum_j (\lambda_j P_N P_j^s P_N + P_N D_j P_N)$.
- **Mathematical note**: Because $P_N$ need not commute with $P_j^s$, the compressed projections
  $P_N P_j^s P_N$ are neither idempotent nor mutually orthogonal, so the resolvent of $\mathbb{U}_N$
  does not equal the termwise series in line 382 in general. Moreover, for an infinite sum with
  non-decaying eigenvalues (such as an infinite-rank diagonalizable unitary operator), Galerkin
  compressions can exhibit spectral pollution at interior points of $\Gamma$. When the Kato
  expansion is finite (finite-rank $\mathbb{U}$) or $\mathbb{U}$ is compact with self-adjoint
  $P_N \to I$ strongly, $\|P_N \mathbb{U} P_N - \mathbb{U}\| \to 0$ and strong resolvent convergence
  holds on all of $\Gamma$; for general bounded $\mathbb{U}$, strong resolvent convergence holds
  unconditionally on the exterior region $\|\mathbb{U}\| < |\lambda|$.
- **Lean counterexample**: `Papers.arxiv_2312_15837.blockUnitaryOp` in
  `Papers/arxiv_2312_15837/SpectralConvergenceCounterexamples.lean` constructs a diagonalizable
  unitary operator on $\ell^2(\mathbb{N})$ with simple eigenvalues (`injective_blockEigenval`,
  `kato_properties_blockEigenProj`) and coordinate prefix projections $P_N \to I$ strongly
  (`natPrefixProj_properties`) such that $1/2 \in \Gamma$
  (`one_half_mem_commonResolventSet_blockUnitaryOp`), yet
  $\|R_{P_{2k} \mathbb{U} P_{2k}}(1/2)\| \ge k + 3$ for every $k \in \mathbb{N}$
  (`le_norm_opResolvent_galerkinCompression_blockUnitaryOp`), refuting strong resolvent convergence
  on $\Gamma$ (`not_convergesStronglyResolvent_blockUnitaryOp`).
- **Sharp formalized statements**:
  - `Papers.arxiv_2312_15837.convergesStronglyResolvent_galerkinCompression_of_isCompactOperator`
    and `Papers.arxiv_2312_15837.convergesStronglyResolvent_galerkinCompression_of_kato` (compact
    and finite-rank Kato operators on all of $\Gamma$, witnessed unconditionally on $\ell^2(\mathbb{N})$
    by `Papers.arxiv_2312_15837.kato_and_normal_resolvent_convergence_witness`).
  - `Papers.arxiv_2312_15837.convergesStrongly_opResolvent_galerkinCompression_of_norm_lt`
    (arbitrary bounded operators for $\|\mathbb{U}\| < |\lambda|$).

#### 2c. Lemma 3 (`KSD.tex:390–393`): Unit-Disk Stability of Compressed Spectra

- **Source statement**: Under the assumption of Proposition 1 that $\sigma(\mathbb{U})$ is
  contained in the closed unit disk (and $\mathbb{U}$ is scalar-type spectral, line 396), Lemma 3
  states that $\sigma(\mathbb{U}_N)$ is also contained in the closed unit disk.
- **Mathematical note**: A non-normal scalar-type spectral operator (similar to a normal operator
  via an ill-conditioned similarity) can have spectrum inside the open unit disk while having
  numerical range and operator norm larger than $1$; compressing by an orthogonal projection $P_N$
  can then produce eigenvalues outside the closed unit disk. When $\mathbb{U}$ is a contraction
  ($\|\mathbb{U}\| \le 1$) — in particular, whenever $\mathbb{U}$ is normal with
  $\sigma(\mathbb{U}) \subseteq \overline{\mathbb{D}}$, or unitary on $L^2(\mu)$ — and
  $\|P_N\| \le 1$, we have $\|P_N \mathbb{U} P_N\| \le 1$ and $\sigma(\mathbb{U}_N) \subseteq \overline{\mathbb{D}}$.
- **Lean counterexample**: `Papers.arxiv_2312_15837.nonNormalScalarOpFin2` in
  `Papers/arxiv_2312_15837/SpectralConvergenceCounterexamples.lean` exhibits the scalar-type
  spectral operator $\mathbb{U} = \begin{pmatrix} 1/2 & 4 \\ 0 & -1/2 \end{pmatrix}$ on
  `EuclideanSpace ℂ (Fin 2)` with $\sigma(\mathbb{U}) = \{1/2, -1/2\} \subset \mathbb{D}$ and a
  strong-limit sequence of orthogonal projections `diagProjSeqFin2` for which
  $2 \in \sigma(P_0 \mathbb{U} P_0)$ (`two_mem_spectrum_galerkinCompression_nonNormalScalarOpFin2`).
- **Sharp formalized statements**:
  - `Papers.arxiv_2312_15837.norm_galerkinCompression_le_one_and_spectrum_subset_closedBall`
    (contractions $\|\mathbb{U}\| \le 1$ under contractive projections $\|P_N\| \le 1$).
  - `Papers.arxiv_2312_15837.spectrum_galerkinCompression_subset_closedBall_of_isStarNormal` and
    `Papers.arxiv_2312_15837.spectrum_galerkinCompression_subset_closedBall_of_mem_unitary`.

#### 2d. Proposition 1 & Theorem 4 (`KSD.tex:385–403`): Functional Calculus Convergence and Spectral Inclusivity

- **Source statement**: Proposition 1 states that if $\sigma(\mathbb{U}) \subseteq \overline{\mathbb{D}}$
  and $\mathbb{U}_N \to \mathbb{U}$ in the strong resolvent sense, then
  $f(\mathbb{U}_N) \to f(\mathbb{U})$ strongly for smooth bounded $f$; Theorem 4 deduces via a
  smooth bump function $f$ supported in $B_\epsilon(\lambda)$ that
  $\sigma(\mathbb{U}) \subseteq \lim_{N \to \infty} \sigma(\mathbb{U}_N)$.
- **Mathematical note**: Even when $\mathbb{U}$ is normal (hence scalar-type spectral) with
  $\sigma(\mathbb{U}) = \overline{\mathbb{D}}$ and $\mathbb{U}_N = P_N \mathbb{U} P_N \to \mathbb{U}$
  in the strong resolvent sense on all of
  $\Gamma = \mathbb{C} \setminus (\sigma(\mathbb{U}) \cup \bigcup_N \sigma(\mathbb{U}_N)) = \{|\lambda| > 1\}$,
  the Galerkin compressions $\mathbb{U}_N$ need not be normal or scalar-type spectral: Maeda's
  $C^\infty$ functional calculus for scalar-type spectral operators invoked at line 396 need not
  apply to $\mathbb{U}_N$, and nonzero nilpotent compressions satisfy $\sigma(\mathbb{U}_N) = \{0\}$,
  missing boundary and interior points of $\sigma(\mathbb{U})$. When the approximating operators
  $\mathbb{U}_N$ and limit $\mathbb{U}$ are normal with spectra in $\overline{\mathbb{D}}$ and
  $\mathbb{U}_N \to \mathbb{U}$ in the strong resolvent sense, Weierstrass trigonometric-polynomial
  approximation yields $f(\mathbb{U}_N) \to f(\mathbb{U})$ strongly for all continuous (in particular
  $C^\infty$) $f$ on $\overline{\mathbb{D}}$, and the smooth-bump proof of Theorem 4 goes through
  verbatim. Likewise, for arbitrary bounded operators under operator-norm convergence
  $\|\mathbb{U}_N - \mathbb{U}\| \to 0$ (covering compact and finite-rank Kato operators), isolated
  spectral points cannot disappear.
- **Lean counterexamples**:
  - `Papers.arxiv_2312_15837.radialBilateralShiftOp`, `Papers.arxiv_2312_15837.radialBoxProj`,
    and `Papers.arxiv_2312_15837.radialBilateralShiftOp_resolvent_counterexample` in
    `Papers/arxiv_2312_15837/SpectralConvergenceCounterexamples.lean` construct on
    $\ell^2(\mathbb{N} \times \mathbb{Z})$ a normal, scalar-type spectral contraction
    $(\mathbb{U} x)_{k, m} = r_k x_{k, m-1}$ (`isStarNormal_radialBilateralShiftOp`,
    `isScalarTypeSpectral_radialBilateralShiftOp`, `norm_radialBilateralShiftOp_le_one`) with dense
    weights $\{r_k\} \subset [0, 1]$ so that $\sigma(\mathbb{U}) = \overline{\mathbb{D}}$ and
    $1 \in \sigma(\mathbb{U})$ (`spectrum_radialBilateralShiftOp_eq_closedBall`), together with
    coordinate-box orthogonal projections $P_N \to I$ strongly (`isStarProjection_radialBoxProj`,
    `convergesStrongly_radialBoxProj`) for which $\mathbb{U}_N = P_N \mathbb{U} P_N \to \mathbb{U}$
    in the strong resolvent sense on **all** of $\Gamma = \{|\lambda| > 1\}$
    (`convergesStronglyResolvent_radialBilateralShiftOp`), while every compression satisfies
    $\mathbb{U}_N^{2N+2} = 0$, $\sigma(\mathbb{U}_N) \subseteq \overline{\mathbb{D}}$, and
    $\sigma(\mathbb{U}_N) \cap B_{1/2}(1) = \emptyset$ (and for every $N \ge 1$, $\mathbb{U}_N \ne 0$
    is neither normal nor scalar-type spectral).
  - `Papers.arxiv_2312_15837.bilateralShiftOp`, `Papers.arxiv_2312_15837.intBoxProj`, and
    `Papers.arxiv_2312_15837.spectrum_galerkinCompression_bilateralShiftOp_inter_ball_eq_empty`
    prove on $\ell^2(\mathbb{Z})$ that the unitary bilateral shift $W$ satisfies $1 \in \sigma(W)$
    and $P_N \to I$ strongly via orthogonal box projections while
    $\sigma(P_N W P_N) \cap B_{1/2}(1) = \emptyset$ for every $N$.
- **Sharp formalized statements**:
  - `Papers.arxiv_2312_15837.ConvergesStronglyResolvent.cfc_of_isStarNormal_closedBall`,
    `Papers.arxiv_2312_15837.ConvergesStronglyResolvent.cfc_of_contDiff_closedBall`, and
    `Papers.arxiv_2312_15837.ConvergesStronglyResolvent.borelCalculus_of_isStarNormal_closedBall`
    (Proposition 1 for normal unit-disk sequences).
  - `Papers.arxiv_2312_15837.spectral_inclusivity_of_convergesStronglyResolvent_isStarNormal`
    (Theorem 4 via smooth bump functions and projection-valued measures for normal unit-disk
    sequences, jointly witnessed on $\ell^2(\mathbb{N})$ by
    `Papers.arxiv_2312_15837.kato_and_normal_resolvent_convergence_witness`) and
    `Papers.arxiv_2312_15837.spectral_inclusivity_isolated_of_tendsto_norm`
    (isolated spectral inclusivity under norm convergence).

### 3. Substitution of Orthonormal DMD Schur Modes Prior to $\boldsymbol{\Psi}_x = \mathbf{X}^T$ in Corollary 2

- **Compiled source location**: Section 4.4.1 ("Choosing a subset of modes"), Corollary 2,
  `KSD.tex:1049–1063` (`arXiv:2312.15837v2`).
- **Source statement**: For $B = \Xi^T(:, [i_1, \dots, i_\ell])$,
  $C = \boldsymbol{\zeta}_x(:, [i_1, \dots, i_\ell])$, and $\Omega = \mathrm{diag}(\omega_i)_{i=1}^m$
  with $\omega_i > 0$, Corollary 2 writes the optimal Frobenius weight vector (line 1054) as
  $$\boldsymbol{\alpha} = \mathrm{diag}\!\left(\frac{1}{\sum_{k=1}^m \omega_k^2 |\zeta_{i_j}(\mathbf{x}_k)|^2}\right)_{j=1}^\ell \left[(C^* \circ (Q(:, [i_1, \dots, i_\ell])^T V^T \mathbf{X} \Omega^2)) \mathbf{1}\right],$$
  and then specializes to $\boldsymbol{\Psi}_x = \mathbf{X}^T$ at line 1057 to conclude
  $\boldsymbol{\alpha} = (1, \dots, 1)^T$.
- **Mathematical note**: In the proof at line 1062, the derivation rewrites
  $B^* \mathbf{X} = (\overline{Z}(:, [i_1, \dots, i_\ell]))^* \mathbf{X} = Q(:, [i_1, \dots, i_\ell])^T V^T \mathbf{X}$
  and applies the orthonormal-column formula of Corollary 1 ($B^* B = I_\ell$). Both identities
  $\Xi^T = \overline{Z} = \overline{V Q}$ (where $V \in \mathbb{C}^{N \times r}$ vs.
  $\mathbf{X} \in \mathbb{C}^{n \times m}$) and $B^* B = I_\ell$ come from Proposition 3's
  coordinate-dictionary hypothesis $\boldsymbol{\Psi}_x = \mathbf{X}^T$ ($N = n$): for a general
  nonlinear EDMD dictionary $\boldsymbol{\Psi}_x \in \mathbb{C}^{m \times N}$, the dimensions $N$
  and $n$ need not match, and even when $N = n$ with $\boldsymbol{\Psi}_x \ne \mathbf{X}^T$, the
  least-squares mode matrix $\Xi = \boldsymbol{\zeta}_x^\dagger \mathbf{X}^T$ need not have
  orthonormal columns ($B^* B \ne I_\ell$).
- **Lean counterexample**: `Papers.arxiv_2312_15837.corollary_4_11_general_edmd_discrepancy_counterexample`
  in `Papers/arxiv_2312_15837/ModeSubsetAndForecasting.lean` constructs concrete $2 \times 2$
  matrices over $\mathbb{C}$ (snapshots $\mathbf{X} = 2 I_2$ with scaled dictionary
  $\psi_k(\mathbf{x}) = \frac{1}{2} x_k$ giving $\boldsymbol{\Psi}_x = I_2 \ne \mathbf{X}^T$,
  $Q = I_2$, $\Omega = I_2$, $\ell = 1$ selecting index $0$) satisfying all standing hypotheses of
  Corollary 2, for which $B = (2, 0)^T$ has $B^* B = (4) \ne I_1$, the true unique Frobenius
  minimizer of $\|(\mathbf{X} - B \, \mathrm{diag}(\boldsymbol{\alpha}) \, C^T)\Omega\|_F$ is
  $\boldsymbol{\alpha}_{\mathrm{opt}} = (1)$, whereas the unnormalized formula in line 1054
  evaluates to $(2) \ne \boldsymbol{\alpha}_{\mathrm{opt}}$.
- **Sharp formalized statements**:
  - `Papers.arxiv_2312_15837.orthonormal_schurVectors_modeSubset_ls`: proves line 1054 verbatim
    when $N = n$ and $B = \overline{Z}(:, \mathrm{idx})$ consists of selected conjugate Schur
    vectors ($B^* B = I_\ell$).
  - `Papers.arxiv_2312_15837.dmd_modeSubset_optimal_weights_eq_one`: proves lines 1057–1058 that
    when $\boldsymbol{\Psi}_x = \mathbf{X}^T$, $B = \Xi^T(:, \mathrm{idx}) = \overline{Z}(:, \mathrm{idx})$
    and the unique optimal Frobenius reconstruction weights equal $\boldsymbol{\alpha} = (1, \dots, 1)^T$.
  - `Papers.arxiv_2312_15837.edmd_observable_modeSubset_ls`: proves the general arbitrary-dictionary
    EDMD formula $\boldsymbol{\alpha} = ((B^* B) \circ (C^* \Omega^2 C))^{-1} [(C^* \circ (B^* \mathbf{X} \Omega^2)) \mathbf{1}]$
    for $B = \Xi^T(:, \mathrm{idx}) = (\mathbf{X} \overline{W} \Sigma^{-1} \overline{Q})(:, \mathrm{idx})$
    at arbitrary feature dimension $N$ and state dimension $n$.
