# Formalization of `arXiv:2307.11439v1`: *The $\mathfrak{S}_k$-Circular Limit of Random Tensor Flattenings*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

This document records mathematical discrepancies found in the compiled text of
`tensor-hyper.tex` (`arXiv:2307.11439v1`, *The
$\mathfrak{S}_k$-circular limit of random tensor flattenings*, Stéphane Dartois, Camille Male,
and Ion Nechita), together with standard-Lean-axioms counterexamples and sharp amended theorems
formalized in `namespace Papers.arxiv_2307_11439`. Every entry below is a local repairable
discrepancy: all sound statements, amended theorems, and downstream results are proved under
standard Lean axioms.

### 1. Missing Centering Hypothesis in Lemma 2.14

- **Source location**: `tensor-hyper.tex:365-367` (Lemma 2.14 in `arXiv:2307.11439v1`).
- **Note**: Lemma 2.14 states that an $\mathfrak{S}_k$-circular
  collection $\mathbf{m}$ is scalar circular / part of a semicircular system whenever all pairwise
  conditional expectations $\mathcal{E}(m_1^{\varepsilon_1} m_2^{\varepsilon_2})$ are scalar
  multiples of the identity $u_{\mathrm{id}}$, without requiring $\mathbf{m}$ to be centered
  ($\mathcal{E}(m_j) = 0$). Without centering, $\mathcal{E}(m_j)$ shifts the scalar free cumulants
  at order $4$ and breaks semicircular factorization.
- **Counterexample**: [`Papers.arxiv_2307_11439.not_compareFreeness_without_centered`](Papers/arxiv_2307_11439/SkCircularFreeness.lean#L520-L544)
  constructs the singleton family $m = u_{(0\,1)}$ in the self-space
  $(\mathbb{C}[\mathfrak{S}_2], \mathrm{id}, \phi)$: $m$ is $\mathfrak{S}_2$-circular with
  $\mathcal{E}(m^{\varepsilon_1} m^{\varepsilon_2}) = 1$, yet $\phi(u_{(0\,1)}^4) = 1 \ne 2 =
  C_2$, so `StarPolynomial.withStar m` is not a semicircular system.
- **Formalization**: [`Papers.arxiv_2307_11439.isSemicircularSystem_of_isSkCircular`](Papers/arxiv_2307_11439/SkCircularFreeness.lean#L334-L419)
  and [`Papers.arxiv_2307_11439.isStarFreelyIndependentElements_of_isSkCircular`](Papers/arxiv_2307_11439/SkCircularFreeness.lean#L424-L449)
  prove both conclusions under the missing `IsSkCentered S m` hypothesis.

### 2. Ginibre Dimension Scaling and Diluted Normalization in Example 1.3

- **Source location**: `tensor-hyper.tex:135, 137-143` (Example 1.3, items 1 and 2, Eq. (1.4) in `arXiv:2307.11439v1`).
- **Note**:
  1. Item 1 (`tensor-hyper.tex:135`) writes the matrix normalization $\sqrt{N}\, M_N$ rather than
     the order-$2k$ scaling $N^{k/2} M_N$ needed for Hypothesis 1.2.
  2. Item 2 (`tensor-hyper.tex:137-143`, Eq. (1.4)) defines the diluted tensor via
     $\sigma_N^{-2}(x - \alpha p_N)$ with $\sigma_N = N^k p_N (\beta^2 - |\alpha|^2 p_N)$ and
     places no decay condition on $p_N$ (or centering $\alpha = 0$) when $N^k p_N \to \infty$. The
     literal $\sigma_N^{-2}$ scaling drives $N^k \mathbb{E}[|m_N|^2] = \sigma_N^{-3} \to 0$ instead
     of $\beta^2 > 0$. Moreover, even after correcting the prefactor to $(N^k p_N)^{-1/2}$ (with
     non-centered $\alpha \ne 0$ and constant $p_N = 1/3$), $N^k \mathbb{E}[|m_N|^2] = 2/3 \ne
     \beta^2 = 1$, so $p_N \to 0 \lor \int y\,d\mu = 0$ is needed for the limit parameter to equal
     $(\int \|y\|^2\,d\mu, \int y^2\,d\mu)$.
- **Counterexamples**:
  - [`Papers.arxiv_2307_11439.not_example1_literal_sqrtN`](Papers/arxiv_2307_11439/TensorExamples.lean#L493-L581)
    disproves `IsRandomTensorModel` for every $k \ge 2$ on the literal $\sqrt{N}$-normalized
    real and complex Ginibre tensors
    ([`Papers.arxiv_2307_11439.realGinibreLiteralTensor`](Papers/arxiv_2307_11439/TensorExamples.lean#L456-L458)
    and [`Papers.arxiv_2307_11439.complexGinibreLiteralTensor`](Papers/arxiv_2307_11439/TensorExamples.lean#L473-L476)),
    proving $N^k \mathbb{E}[\|m_N\|^2] = N^{k-1} \to \infty$.
  - [`Papers.arxiv_2307_11439.not_example2_literal_normalization`](Papers/arxiv_2307_11439/TensorExamples.lean#L844-L1024)
    disproves both the literal $\sigma_N^{-2}$ normalization and constant $p_N = 1/3$ under
    $(N^k p_N)^{-1/2}$ scaling when $\alpha = 1 \ne 0$.
- **Formalization**: [`Papers.arxiv_2307_11439.isRandomTensorModel_realGinibre`](Papers/arxiv_2307_11439/TensorExamples.lean#L185-L257)
  and [`Papers.arxiv_2307_11439.isRandomTensorModel_complexGinibre`](Papers/arxiv_2307_11439/TensorExamples.lean#L317-L452)
  use the $N^{k/2}$ normalization, and [`Papers.arxiv_2307_11439.isRandomTensorModel_diluted`](Papers/arxiv_2307_11439/TensorExamples.lean#L1030-L1188)
  (and [`Papers.arxiv_2307_11439.isRandomTensorModel_diluted_of_singleton_zero`](Papers/arxiv_2307_11439/TensorExamples.lean#L1192-L1200))
  prove `IsRandomTensorModel` under the $(N^k p_N)^{-1/2}$ scaling and the sharp condition
  `Tendsto p atTop (𝓝 0) ∨ ∫ y, y ∂μ = 0`.

### 3. Twist-Inverse and Extraneous-$\tau$ Formulas in Section 5.3.2

- **Source location**: `tensor-hyper.tex:1037-1055` (Section 5.3.2 in `arXiv:2307.11439v1`).
- **Note**: In the twisted $6$-edge hypergraph $T_2 = T^\pi$:
  1. Line 1039 (and line 1049) inserts an extraneous factor $\tau^{\varepsilon_6}$ into the
     $\{1, 6\}$ dependence equation.
  2. Lines 1037–1039 write inconsistent twist permutations $(\mu_1 \sqcup \mathrm{id})$,
     $(\mu_2 \sqcup \mu_1^{-1})$, and $(\mathrm{id} \sqcup \mu_2^{-1})$ (mixing up $\eta_i$ and
     $\mu_i$ and inverting $\mu_1, \mu_2$ incompatibly): for $\eta_2$ a $3$-cycle (so
     $\eta_2^{-1} \ne \eta_2$), no choice of $(\mu_1, \mu_2)$ satisfies those three equations even
     after removing $\tau^{\varepsilon_6}$.
  3. Lines 1049–1055 write the gluing permutation on the wrong side of $M_{N,\sigma_i}$.
- **Counterexample**: [`Papers.arxiv_2307_11439.exampleT2_source_twist_counterexample`](Papers/arxiv_2307_11439/TwistedExampleT2.lean#L604-L679)
  refutes both the $\tau^{\varepsilon_6}$-free inconsistent-inverse system (for $k = 3$, $\eta_1 =
  (0\,1)$, $\eta_2 = (0\,2\,1)$) and the $\tau^{\varepsilon_6}$ equation for every $\mu_2 \in
  \mathfrak{S}_3$.
- **Formalization**: [`Papers.arxiv_2307_11439.entryTuple_exampleT2_pair23_iff`](Papers/arxiv_2307_11439/TwistedExampleT2.lean#L148-L163),
  [`Papers.arxiv_2307_11439.entryTuple_exampleT2_pair14_iff`](Papers/arxiv_2307_11439/TwistedExampleT2.lean#L167-L182),
  [`Papers.arxiv_2307_11439.entryTuple_exampleT2_pair05_iff`](Papers/arxiv_2307_11439/TwistedExampleT2.lean#L186-L201),
  and [`Papers.arxiv_2307_11439.tendsto_tauZero_exampleT2_sub_prod_phiN`](Papers/arxiv_2307_11439/TwistedExampleT2.lean#L566-L594)
  establish the exact $(\eta_1^{-1} \sqcup 1)$, $(\eta_2^{-1} \sqcup \eta_1^{-1})$,
  $(1 \sqcup \eta_2^{-1})$ covariance identities and the $N \to \infty$ injective trace limit.

### 4. Missing Conjugate Right-Shift Condition in Lemma 2.21 and Corollary 2.19

- **Source location**: `tensor-hyper.tex:482-542` (Corollary 2.19, Lemma 2.21, Eqs. (2.13)–(2.14) in `arXiv:2307.11439v1`).
- **Note**:
  1. Lemma 2.21 assumes only the cross-vanishing condition
     Eq. (2.13) and the left-shift vanishing condition Eq. (2.14)
     ($\sum_{\mu_1, \mu_2} a(\eta \mu_1, \mu_2)\,\overline{a(\mu_1, \mu_2)} = 0$ for $\eta \ne 1$),
     which ensures that $\mathcal{E}(s s^*)$ is scalar, while omitting the conjugate right-shift
     condition $\sum_{\mu_1, \mu_2} a(\mu_1, \eta \mu_2)\,\overline{a(\mu_1, \mu_2)} = 0$
     ($\eta \ne 1$) required for $\mathcal{E}(s^* s)$ to be scalar. For $k \ge 2$, $\mathcal{E}(s^* s)$
     can remain non-scalar, preventing scalar circularity and $*$-freeness.
  2. Corollary 2.19 inherits the same omission: when $k \ge 2$, weights
     $a_\rho(\eta_1, \eta_2) = b_\rho(\eta_1) \chi_\rho(\eta_2)$ with $b_\rho(\eta_1) =
     \delta_{\eta_1, 1}$ satisfy the stated left-shift condition, yet for the trivial representation
     $\rho_0$ ($\chi_{\rho_0} \equiv 1$), $\mathcal{E}(s_{\rho_0}^* s_{\rho_0})$ is non-scalar and
     scalar circularity fails.
- **Counterexamples**:
  - [`Papers.arxiv_2307_11439.witness_k2_erratum_moments`](Papers/arxiv_2307_11439/FreeLinearCombRepairs.lean#L354-L440)
    and [`Papers.arxiv_2307_11439.not_lem_free_with_coeff_SN_without_right_shift`](Papers/arxiv_2307_11439/FreeLinearCombRepairs.lean#L500-L558)
    show at $k = 2$, $(c, c') = (1, 0)$ that $s$ and $s'$ satisfy Eqs. (2.13) and
    (2.14) and are $\mathfrak{S}_2$-free, yet
    $\mathcal{E}(s^* s) = 2 \cdot 1 + 2 u_{(0\,1)} \notin \mathbb{C} \cdot 1$ and
    $\phi((s^* s)^2) = 12 \ne 8 = 2 \phi(s^* s)^2$, so neither $(s, s')$ nor any scalar multiple
    $q s$ is scalar circular.
  - [`Papers.arxiv_2307_11439.not_cor_freeLinearCombi1_circular_without_right_shift`](Papers/arxiv_2307_11439/IrrepLinearComb.lean#L211-L250)
    exhibits the same obstruction inside Corollary 2.19 at $k = 2$ on
    the trivial irrep $i_0$.
- **Repairs**:
  - $\mathfrak{S}_k$-freeness and $\mathfrak{S}_k$-circularity are valid as stated and proved in
    [`Papers.arxiv_2307_11439.isSkFree_linearComb_of_forall`](Papers/arxiv_2307_11439/FreeLinearComb.lean#L472-L487),
    [`Papers.arxiv_2307_11439.isSkFree_pair_linearComb_iff`](Papers/arxiv_2307_11439/FreeLinearComb.lean#L492-L538),
    and [`Papers.arxiv_2307_11439.isSkFree_linearCombi_irrep`](Papers/arxiv_2307_11439/IrrepLinearComb.lean#L121-L147).
  - Scalar semicircularity and $*$-freeness are proved under two-sided shift vanishing in
    [`Papers.arxiv_2307_11439.isStarFreelyIndependent_linearComb_of_right_shift`](Papers/arxiv_2307_11439/FreeLinearCombRepairs.lean#L627-L666),
    [`Papers.arxiv_2307_11439.isStarFreelyIndependent_pair_linearComb_of_right_shift`](Papers/arxiv_2307_11439/FreeLinearCombRepairs.lean#L671-L715),
    and for Corollary 2.19 either at $k = 1$
    ([`Papers.arxiv_2307_11439.isStarFreelyIndependent_linearCombi_irrep_of_k_eq_one`](Papers/arxiv_2307_11439/IrrepLinearComb.lean#L254-L283))
    or for general $k \ge 1$ using diagonal shifted-orthogonal weights
    [`Papers.arxiv_2307_11439.isStarFreelyIndependent_linearCombi_diagonal`](Papers/arxiv_2307_11439/IrrepLinearComb.lean#L290-L341)
    and [`Papers.arxiv_2307_11439.isStarFreelyIndependent_linearCombi_diag_irrep`](Papers/arxiv_2307_11439/IrrepLinearComb.lean#L347-L378)
    (with joint non-vacuity verified for all $k \ge 2$ in
    [`Papers.arxiv_2307_11439.nonvacuity_linearCombi_diag_irrep`](Papers/arxiv_2307_11439/IrrepLinearComb.lean#L383-L407)).

### 5. Normalization Factor of $S_{3,N}$ and Positivity Hypothesis $c + \Re c' > 0$ in Corollary 1.5

- **Source location**: `tensor-hyper.tex:184-192, 599` vs `605` (Corollary 1.5 and Lemma 2.24 in `arXiv:2307.11439v1`).
- **Note**:
  1. The definition of $S_{3,N}$ at `tensor-hyper.tex:186` (and line 599) has a factor
     $2\sqrt{(2k)!\,k!\,(c + \Re c')}$ in the denominator, whereas the proof at
     `tensor-hyper.tex:605` uses $\sqrt{2 (2k)!\,k!\,(c + \Re c')}$ (`2` inside the square root).
     With the factor $2$ outside the square root, the limiting second moment is $1 / (2 \cdot k!)$
     rather than $1 / k!$, so weak convergence to $(1 - k!^{-1}) \delta_0 + k!^{-1} \mathrm{SC}$
     fails even for real Ginibre tensors at $k = 1$.
  2. Corollary 1.5 omits the positivity condition $c + \Re c' > 0$ needed so that
     the square-root normalization is positive; for $c + \Re c' = 0$ (e.g. $i M_N^{\mathrm{real}}$
     with $(c, c') = (1, -1)$), $S_{3,N}$ vanishes identically and its empirical spectral measure is
     $\delta_0$.
- **Counterexamples**:
  - [`Papers.arxiv_2307_11439.not_mainAppl_S3_literal_factor`](Papers/arxiv_2307_11439/QuantumStateErrata.lean#L77-L254)
    disproves convergence of [`Papers.arxiv_2307_11439.hermSymTensorMatLiteral`](Papers/arxiv_2307_11439/QuantumStateProjectors.lean#L84-L88)
    to `dilutedSCMeasure 1` for real Ginibre tensors at $k = 1$.
  - [`Papers.arxiv_2307_11439.not_mainAppl_c_add_re_eq_zero`](Papers/arxiv_2307_11439/QuantumStateErrata.lean#L327-L414)
    disproves convergence for every $k \ge 1$ when $(c, c') = (1, -1)$ using
    [`Papers.arxiv_2307_11439.iRealGinibreTensor`](Papers/arxiv_2307_11439/QuantumStateErrata.lean#L258-L260).
- **Formalization**: [`Papers.arxiv_2307_11439.limitCondExp_limitHermSym3_mul_unit`](Papers/arxiv_2307_11439/QuantumStateInternal.lean#L536-L548)
  and [`Papers.arxiv_2307_11439.tendsto_avgSpectralMeasure_hermSym3`](Papers/arxiv_2307_11439/QuantumStates.lean#L406-L477)
  establish Lemma 2.24 and Corollary 1.5 item 2 for the repaired
  matrix [`Papers.arxiv_2307_11439.hermSymTensorMat`](Papers/arxiv_2307_11439/QuantumStateProjectors.lean#L101-L105)
  under the positivity hypothesis `0 < c + c'.re` (alongside item 1 in
  [`Papers.arxiv_2307_11439.tendsto_avgSpectralMeasure_sym1`](Papers/arxiv_2307_11439/QuantumStates.lean#L350-L374)
  and [`Papers.arxiv_2307_11439.tendsto_avgSpectralMeasure_alt2`](Papers/arxiv_2307_11439/QuantumStates.lean#L378-L402)).

## Source & Attribution

- **Title**: *The $\mathfrak S_k$-circular limit of random tensor flattenings*
- **Author(s)**: Stéphane Dartois, Camille Male, Ion Nechita
- **Copyright**: Copyright © 2023 Stéphane Dartois, Camille Male, Ion Nechita (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2307.11439 (`arXiv:2307.11439`, formalized version `arXiv:2307.11439v1`); arXiv math.PR (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a complete, `sorry`-free Lean 4 formalization of `arXiv:2307.11439v1`
(`tensor-hyper.tex`) inside `namespace Papers.arxiv_2307_11439`,
organized into concrete leaf modules under `Papers/arxiv_2307_11439/`.

- **Canonical carriers**: The formalization builds directly on `Mathlib` and `TauCeti` carriers
  (`Equiv.Perm (Fin k)`, `Equiv.Perm (Fin (2 * k))`, `TauCeti.orbitCount`, `Equiv.Perm.sign`,
  `TauCeti.NoncrossingPartition`, `Finpartition.IsPairing`, `TauCeti.StarPolynomial`,
  `TauCeti.freeCumulant`, `TauCeti.IsSemicircular`, `TauCeti.IsSemicircularSystem`,
  `TauCeti.IsCircular`, `TauCeti.IsStarFreelyIndependentElements`, `FDRep ℂ (Equiv.Perm (Fin k))`,
  `TauCeti.spechtChar`, `TauCeti.irreducibleCharacter`,
  `TauCeti.Representation.primitiveCentralIdempotent`, `Matrix.spectralMeasure`,
  `ProbabilityTheory.gaussianReal`, `TauCeti.Probability.marchenkoPastur`,
  `TauCeti.Probability.semicircleReal`, and `MeasureTheory.ProbabilityMeasure`).
- **Compiled figures & source scope**: All mathematical constructions, hypergraph definitions, and
  proofs referenced by the three `\includegraphics`-compiled figures in `tensor-hyper.tex`
  (`fig_1_Test_Graph.pdf` at `tensor-hyper.tex:890`, `fig_4_Algo.pdf` at `:1105`, and
  `fig_6_TopologicalConclusion2022.pdf` at `:1209`) are formalized. Five additional asset files
  residing in the source archive (`fig_2_Test_Injectif.pdf`,
  `fig_3_Test_Injectif_2.pdf`, `fig_5_Path.pdf`, `fig_Prelim_1_Action.pdf`, and `MP.png`) are
  not included via `\includegraphics` in `tensor-hyper.tex`.
- **Formalization notes & repairs**: Five repairable mathematical discrepancies in `arXiv:2307.11439v1`
  are documented in [`## Formalization Notes`](#formalization-notes),
  each accompanied by a machine-checked counterexample under standard Lean axioms and a sharp
  amended theorem establishing the intended conclusion and all downstream claims:
  1. Omission of `IsSkCentered` in Lemma 2.14 (`tensor-hyper.tex:365-367`).
  2. Matrix-case $\sqrt{N}$ vs. $N^{k/2}$ normalization and literal $\sigma_N^{-2}$ / missing
     $p_N \to 0 \lor \alpha = 0$ condition in Example 1.3 (`tensor-hyper.tex:135, 137-143`).
  3. Extraneous $\tau^{\varepsilon_6}$, swapped $\eta_i/\mu_i$ inverses, and matrix-side mismatch in
     Section 5.3.2 (`tensor-hyper.tex:1037-1055`).
  4. Omission of the conjugate right-shift vanishing condition for $\mathcal{E}(s^* s)$ in
     Lemma 2.21 and Corollary 2.19
     (`tensor-hyper.tex:482-542`).
  5. Normalization constant $2\sqrt{\cdots}$ vs. $\sqrt{2(\cdots)}$ in $S_{3,N}$ and missing
     positivity hypothesis $c + \Re c' > 0$ in Corollary 1.5 (`tensor-hyper.tex:186, 599` vs.
     `605`).

## Module Map

### 1. Flattenings, Finite-$N$ Operator Space, and Random Tensor Hypothesis

| Module | Contents & Paper Correspondence |
|:--- |:--- |
| [`Flattenings.lean`](Papers/arxiv_2307_11439/Flattenings.lean) | `joinIdx`, `permGluing`, `youngSubgroup`, `swapPerm`, `youngSwapSubgroup`, `flattening` (Definition 1.1, Eq. (1.1)) |
| [`PermCondExp.lean`](Papers/arxiv_2307_11439/PermCondExp.lean) | `permMatrix`, `normTrace`, `phiN`, `condExpMat`, `condExpCoeff`, `condExpN`, `cycleCount`, bimodule law (Eq. (2.2)), trace preservation (Eq. (2.4)), Lemma 2.16 (Lemma 2.3, Lemma 2.5) |
| [`CompletePositivity.lean`](Papers/arxiv_2307_11439/CompletePositivity.lean) | `posSemidef_map_condExpMat`, `posSemidef_map_condExpN`, `condExpCoeff_completelyPositive_diag` (Lemma 2.6) |
| [`TensorModel.lean`](Papers/arxiv_2307_11439/TensorModel.lean) | `IsRandomTensorModel` (Hypothesis 1.2), mixed moments, covariance convergence (Section 4), real/complex witnesses |
| [`GroupAlgebra.lean`](Papers/arxiv_2307_11439/GroupAlgebra.lean) | `groupAlgStar`, scoped `SkGroupAlgStar`, `groupAlgBasis`, `unitCoeff` on $\mathbb{C}[\mathfrak{S}_k]$ |
| [`SkProbSpace.lean`](Papers/arxiv_2307_11439/SkProbSpace.lean) | `IsStarProbFunctional`, `IsGroupAlgPos`, `IsCompletelyPositiveToGroupAlg`, `SkProbSpace`, `canonicalState`, `ConvergesInStarDist`, `ConvergesInSkDist` (Definition 2.1, Definition 2.2, Definition 2.7) |

### 2. Operator-Valued Noncrossing Extensions, Cumulants, and $\mathfrak{S}_k$-Freeness

| Module | Contents & Paper Correspondence |
|:--- |:--- |
| [`NcPartitionAux.lean`](Papers/arxiv_2307_11439/NcPartitionAux.lean) | Interval-block extraction (`ncSkipEmb`, `ncBlockEmb`, `ncFirstStart`, `ncFirstBlock`, `ncFirstReduce`), `ncExtension`, `ncStepWord` (Definition-Proposition 2.9) |
| [`NcExtension.lean`](Papers/arxiv_2307_11439/NcExtension.lean) | Scalar factorization `ncExtension_eq_prod_of_scalar` (Remark 2.10, Eq. (2.6)), pairing contraction, bimodule multilinearity |
| [`OpValCumulants.lean`](Papers/arxiv_2307_11439/OpValCumulants.lean) | `opValCumulant`, moment-cumulant formula, uniqueness, and bimodule properties (Definition-Proposition 2.11) |
| [`SkCircularFreeness.lean`](Papers/arxiv_2307_11439/SkCircularFreeness.lean) | `IsSkCentered`, `IsSkCircular`, `IsSkFree` (Definition 2.12), `isSkFree_iff_cov_eq_zero` (Lemma 2.13), repaired Lemma 2.14, and `not_compareFreeness_without_centered` |

### 3. Test Hypergraphs, Loom Bound, and Injective Trace Convergence

| Module | Contents & Paper Correspondence |
|:--- |:--- |
| [`TestHypergraph.lean`](Papers/arxiv_2307_11439/TestHypergraph.lean) | `StarTestHypergraph`, `entryTuple`, `hypergraphTrace`, `hypergraphInjTrace`, quotient & strip hypergraphs, `depClasses` (Section 5.1–5.2: test hypergraphs, trace, injective trace, and dependence classes) |
| [`LoomBound.lean`](Papers/arxiv_2307_11439/LoomBound.lean) | `prefixVerts`, `prefixQuotVerts`, `prefixSkeletonEdges`, `loomQ`, `depExponent_le_zero`, `IsContributingPartition` (Section 5.4, Lemma 5.10) |
| [`FirstBacktrack.lean`](Papers/arxiv_2307_11439/FirstBacktrack.lean) | `pairTwistMatch`, `firstBacktrack`, `firstBacktrackTwist`, and length-2 classification |
| [`PairContraction.lean`](Papers/arxiv_2307_11439/PairContraction.lean) | Contraction of first backtracks, preservation of contributing partitions, noncrossing edge partitions |
| [`ContractionEquiv.lean`](Papers/arxiv_2307_11439/ContractionEquiv.lean) | Bijection `contributingPartitionPairingEquiv` between contributing vertex partitions and $\mathrm{NC}_2(L)$ |
| [`InjectiveTraces.lean`](Papers/arxiv_2307_11439/InjectiveTraces.lean) | `tauZero`, `hypergraphWeight`, Lemma 5.8, asymptotic decay/convergence |
| [`HypergraphExamples.lean`](Papers/arxiv_2307_11439/HypergraphExamples.lean) | Section 5.3 Example $T_1$ and pairwise quotient trace limits |
| [`TwistedExampleT2.lean`](Papers/arxiv_2307_11439/TwistedExampleT2.lean) | Section 5.3.2 twisted Example $T_2$ and `exampleT2_source_twist_counterexample` |

### 4. Limiting $\mathfrak{S}_k^*$-Probability Space, Main Theorem, and Tensor Examples

| Module | Contents & Paper Correspondence |
|:--- |:--- |
| [`LimitSpace.lean`](Papers/arxiv_2307_11439/LimitSpace.lean) | GNS-like quotient limit space `LimitAlg k`, `limitSkProbSpace`, `limitGen`, Corollary 5.11 |
| [`CircularLimit.lean`](Papers/arxiv_2307_11439/CircularLimit.lean) | Lemma 5.12, `mainTh1_skCircularLimit` (Theorem 2.15, Eqs. (2.9)–(2.12)) |
| [`TensorExamples.lean`](Papers/arxiv_2307_11439/TensorExamples.lean) | Ginibre and diluted random tensors (Example 1.3, Eq. (1.4)), repairs, `not_example1_literal_sqrtN`, and `not_example2_literal_normalization` |

### 5. Free Cosets, Linear Combinations, and Symmetric-Group Irreps

| Module | Contents & Paper Correspondence |
|:--- |:--- |
| [`FreeCosets.lean`](Papers/arxiv_2307_11439/FreeCosets.lean) | Cosets of $\mathfrak{S}_{k,k}$ and $\mathfrak{S}_{k,k} \rtimes \langle \tau \rangle$ (Corollary 2.17), scalar circular / $*$-free subcollections (Corollary 2.18) |
| [`FreeLinearComb.lean`](Papers/arxiv_2307_11439/FreeLinearComb.lean) | `limitLinearComb`, `finiteLinearComb`, $\mathfrak{S}_k$-circularity, $\mathfrak{S}_k$-freeness (Lemma 2.21, Eq. (2.13)) |
| [`FreeLinearCombRepairs.lean`](Papers/arxiv_2307_11439/FreeLinearCombRepairs.lean) | Counterexamples `witness_k2_erratum_moments` / `not_lem_free_with_coeff_SN_without_right_shift` and two-sided shift repairs |
| [`IrrepLinearComb.lean`](Papers/arxiv_2307_11439/IrrepLinearComb.lean) | Character convolution (Proposition 2.22), Corollary 2.19, `not_cor_freeLinearCombi1_circular_without_right_shift`, $k=1$ / diagonal repairs (`isStarFreelyIndependent_linearCombi_diagonal`, `isStarFreelyIndependent_linearCombi_diag_irrep`), and `nonvacuity_linearCombi_diag_irrep` |

### 6. Quantum-State Applications and Spectral Convergence

| Module | Contents & Paper Correspondence |
|:--- |:--- |
| [`QuantumStateProjectors.lean`](Papers/arxiv_2307_11439/QuantumStateProjectors.lean) | `symTensorMat` ($S_{1,N}$), `altTensorMat` ($S_{2,N}$), `hermSymTensorMat` ($S_{3,N}'$), `hermSymTensorMatLiteral` ($S_{3,N}$), projectors `symProjAlg`/`altProjAlg` |
| [`QuantumStateInternal.lean`](Papers/arxiv_2307_11439/QuantumStateInternal.lean) | Projector absorption and five-part conditional expectation computation (Lemma 2.24) |
| [`DilutedMoments.lean`](Papers/arxiv_2307_11439/DilutedMoments.lean) | `dilutedMPMeasure`, `dilutedSCMeasure`, compact support, and Catalan moment formulas in `limitSkProbSpace` |
| [`QuantumStates.lean`](Papers/arxiv_2307_11439/QuantumStates.lean) | `avgSpectralMeasure`, weak spectral convergence `tendsto_avgSpectralMeasure_{sym1,alt2,hermSym3}` (Corollary 1.5) |
| [`QuantumStateErrata.lean`](Papers/arxiv_2307_11439/QuantumStateErrata.lean) | Disproofs `not_mainAppl_S3_literal_factor` and `not_mainAppl_c_add_re_eq_zero` for Corollary 1.5 |
