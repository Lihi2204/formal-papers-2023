# Generalized Weighted Composition-Differentiation Operators on Weighted Bergman Spaces

Lean 4 formalization of Molla Basir Ahamed and Taimur Rahman, *Generalized weighted composition-differentiation operators on weighted Bergman spaces* (`arXiv:2308.13197v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero additional axioms or unproved conjectures.

## Formalization Notes

The notes below record five mathematical statement discrepancies identified while formalizing Molla Basir Ahamed and Taimur Rahman, *Generalized weighted composition-differentiation operators on weighted Bergman spaces*, `arXiv:2308.13197v1` (`main.tex`). Each item cites the exact location in `arXiv:2308.13197v1`, explains the underlying mechanism, points to a compiling counterexample on the unweighted Bergman Hilbert space `WeightedBergmanHilbert 0` ($\mathcal{A}^2_0(\mathbb{D})$) in `Papers/arxiv_2308_13197/SourceErrataCounterexamples.lean` satisfying all standing and local hypotheses of the paper, and lists the corresponding amended theorems proved in `ComplexSymmetryNormality.lean`, `SelfAdjointnessKernel.lean`, and `SpectralTheory.lean`.

Routine typographical conventions that do not affect the mathematical statements—such as the stray Hardy-space integral prefix $\frac{1}{2\pi}\int_0^{2\pi}$ on line 262 (superseded by the inner product $\langle f, g \rangle = \int_{\mathbb{D}} f(w)\overline{g(w)}\,\mathrm{d}A_\alpha(w)$ on line 266) or writing $(m - k)$ for $(m - k)!$ in the display formulas of Theorem 4.3 and Corollary 4.1 on lines 760, 762, 770, and 863 (while the proof lines 786–792 and 810–860 compute with $(m - k)!$)—are normalized silently in the formalization.

---

### 1. Cross-Term Cancellation in Multi-Term $\mathcal{C}_{\mu,\eta}$-Symmetry, Self-Adjointness, and Compact Spectra

- **Source location (`arXiv:2308.13197v1`)**:
  - Theorem 2.1 (`main.tex` lines 352–358) and equation `(2.4)` in its proof (lines 394–401).
  - Theorem 2.3 (`main.tex` lines 507–514) and equation `(2.12)` in its proof (lines 546–553).
  - Theorem 4.3 (`main.tex` lines 753–763, proof lines 773–777).
- **Note**:
  In the necessity proof of Theorem 2.1, the reproducing-kernel identity $L_{n,\psi,\phi} \mathcal{C}_{\mu,\eta} K_w(z) = \mathcal{C}_{\mu,\eta} L^*_{n,\psi,\phi} K_w(z)$ yields equality of two $n$-term sums over $k = 1, \dots, n$:
  $$\sum_{k=1}^n \frac{c_k p_k \mu \psi_k(z) (\eta w)^k}{(1 - \eta w \phi(z))^{k + \alpha + 2}} = \sum_{k=1}^n \frac{c_k p_k \mu \psi_k(w) (\eta z)^k}{(1 - \phi(w) \eta z)^{k + \alpha + 2}}.$$
  Equation `(2.4)` (and analogously equation `(2.12)` in Theorem 2.3) equates the $k$-th summands individually for each $k = 1, \dots, n$. When $n \ge 2$, however, distinct differentiation orders can interact across the common denominator powers $(1 - \eta w \phi(z))^{-(k + \alpha + 2)}$ (and any term with $c_k = 0$ leaves $\psi_k$ unconstrained in the operator $L_{n,\psi,\phi}$). Specifically, on $\mathcal{A}^2_0(\mathbb{D})$ ($p_1 = 2$, $p_2 = 6$) with $n = 2$, $c_1 = c_2 = 1$, $\mu = \eta = 1$, $\phi(z) = z/2$, $\psi_1(z) = z^2$, and $\psi_2(z) = \frac{1}{3}z + \frac{1}{6}z^3$, expanding $1 - wz/2$ in the $k = 1$ numerator cancels the mismatched powers against the $k = 2$ numerator so that the summed kernel identity holds identically for both $\mathcal{C}_{1,1}$-symmetry and self-adjointness, even though $\psi_1(z) = z^2$ vanishes to order $2 > 1$ at $0$ and $\psi_2(z)$ vanishes only to order $1 < 2$ at $0$. Because Theorem 4.3 invokes Theorem 2.1 at $\phi(0) = 0$ to specialize $\psi_k(z) = a_k z^k$, this same operator is compact, self-adjoint, and $\mathcal{C}_{1,1}$-symmetric with $\phi(0) = 0$, maps $z \mapsto z^2$ (so $z$ is not an eigenvector), and has nonzero spectrum despite $a_1 = \psi_1'(0) = 0$ and $a_2 = \psi_2''(0)/2 = 0$.
  (In Theorem 4.3 line 762, the $m < n$ eigenvector eigenvalue is also printed with upper limit $\sum_{k=1}^n$ rather than $\sum_{k=1}^m$ as derived on lines 781 and 786.)
- **Lean counterexample**:
  `Papers.arxiv_2308_13197.counterexample_multiTerm_csymmetric_selfAdjoint_spectrum` (`Papers/arxiv_2308_13197/SourceErrataCounterexamples.lean`).
- **Amended Lean statements**:
  - Single-term ($n$-th order and $1$-st order, unconditional): `weightedCompDiffOp_isCSymmetric_iff`, `weightedCompDiffOp_one_isCSymmetric_iff` (`ComplexSymmetryNormality.lean`), `weightedCompDiffOp_isSelfAdjoint_iff`, `weightedCompDiffOp_one_isSelfAdjoint_iff` (`SelfAdjointnessKernel.lean`), `spectrum_weightedCompDiffOp_of_apply_zero_eq_zero`, `spectrum_weightedCompDiffOp_bergman_c1` (`SpectralTheory.lean`).
  - Multi-term exact kernel equivalences, sufficiency directions, and componentwise / monomial-symbol characterizations: `genWeightedCompDiffOp_isCSymmetric_iff_kernel`, `genWeightedCompDiffOp_isCSymmetric_of_symbol`, `genWeightedCompDiffOp_isCSymmetric_componentwise_iff` (`ComplexSymmetryNormality.lean`), `genWeightedCompDiffOp_isSelfAdjoint_iff_kernel`, `genWeightedCompDiffOp_isSelfAdjoint_of_symbol`, `genWeightedCompDiffOp_isSelfAdjoint_componentwise_iff` (`SelfAdjointnessKernel.lean`), `hasEigenvector_monomial_genWeightedCompDiffOp_of_lt`, `hasEigenvector_monomial_genWeightedCompDiffOp_of_le`, `spectrum_genWeightedCompDiffOp_of_monomial_symbol`, and `spectrum_genWeightedCompDiffOp_of_componentwise_isCSymmetric` (`SpectralTheory.lean`).

---

### 2. Normality of Multi-Term $\mathcal{C}_{\mu,\eta}$-Symmetric Operators with $\phi(0) = 0$

- **Source location (`arXiv:2308.13197v1`)**:
  Theorem 2.2 (`main.tex` lines 466–468, proof lines 478–502).
- **Note**:
  The proof of Theorem 2.2 applies Theorem 2.1 under $\phi(0) = 0$ to conclude $\psi_k(z) = a_k z^k$ and $\phi(z) = c z$, which diagonalizes $L_{n,\psi,\phi}$ in the orthonormal basis $\{\gamma_m\}_{m \ge 0}$ and yields $\|L_{n,\psi,\phi} \gamma_m\| = \|L^*_{n,\psi,\phi} \gamma_m\|$. For $n \ge 2$, however, a bounded $\mathcal{C}_{\mu,\eta}$-symmetric operator $L_{n,\psi,\phi}$ with $\phi(0) = 0$ and nonzero weights $\psi_k$ need not be diagonal in $\{\gamma_m\}$ and need not be normal: on $\mathcal{A}^2_0(\mathbb{D})$ with $n = 2$, $c_1 = c_2 = 1$, $\phi(z) = z/2$, $\psi_1(z) = z + i z^2$, and $\psi_2(z) = \frac{i}{3}z + \frac{1}{6}z^2 + \frac{i}{6}z^3$, the operator $L_{2,\psi,\phi}$ is bounded and $\mathcal{C}_{1,1}$-symmetric, yet $L^*_{2,\psi,\phi} L_{2,\psi,\phi}(z)$ and $L_{2,\psi,\phi} L^*_{2,\psi,\phi}(z)$ differ in their $z^2$ Taylor coefficients ($\frac{i}{3}$ versus $-\frac{i}{3}$).
- **Lean counterexample**:
  `Papers.arxiv_2308_13197.counterexample_thm_2_2_not_isStarNormal` (`Papers/arxiv_2308_13197/SourceErrataCounterexamples.lean`).
- **Amended Lean statements**:
  `genWeightedCompDiffOp_isStarNormal_of_monomial_symbol` and `genWeightedCompDiffOp_isStarNormal_of_componentwise_isCSymmetric` (`ComplexSymmetryNormality.lean`), together with the unconditional single-term corollaries `weightedCompDiffOp_isStarNormal_of_apply_zero_eq_zero` and `weightedCompDiffOp_one_isStarNormal_of_apply_zero_eq_zero`.

---

### 3. Vanishing Modal Combinations in the Multi-Term Kernel Formula

- **Source location (`arXiv:2308.13197v1`)**:
  Theorem 3.1 (`main.tex` lines 621–670, specifically lines 631–632).
- **Note**:
  Even when the symbols have the canonical monomial/linear form $\psi_k(z) = a_k z^k$ ($a_k \ne 0$) and $\phi(z) = c_0 z$ ($c_0 \ne 0$) with $m = \min\{k : c_k \ne 0\}$, line 631 passes from $\sum_{k=m}^n c_k \psi_k(z) f^{(k)}(\phi(z)) \equiv 0$ on $\mathbb{D}$ to $f^{(k)}(\phi(z)) \equiv 0$ for every $k \in \{m, \dots, n\}$. Because $L_{n,\psi,\phi}(z^j) = \bigl(\sum_{k=1}^{\min(n,j)} c_k a_k \frac{j!}{(j-k)!} c_0^{j-k}\bigr) z^j$, any degree $j \ge m$ at which this scalar modal sum vanishes places $z^j \notin \mathbb{P}_{m-1}(\mathbb{C})$ into $\ker L_{n,\psi,\phi} = \ker L^*_{n,\psi,\phi}$. For example, on $\mathcal{A}^2_0(\mathbb{D})$ with $n = 2$, $c_1 = c_2 = 1$ ($m = 1$), $\phi(z) = z/2$, $\psi_1(z) = 2z$, and $\psi_2(z) = -z^2$, the operator is bounded and $\mathcal{C}_{1,1}$-symmetric with non-constant $\phi$ and nonzero monomial weights, yet $L_{2,\psi,\phi}(z^2) = 2z \cdot 2(z/2) + (-z^2) \cdot 2 = 0$.
- **Lean counterexample**:
  `Papers.arxiv_2308_13197.counterexample_thm_3_1_monomial_cancellation` (`Papers/arxiv_2308_13197/SourceErrataCounterexamples.lean`).
- **Amended Lean statements**:
  `polySubmodule_le_ker_genWeightedCompDiffOp` (unconditional inclusion $\mathbb{P}_{m-1}(\mathbb{C}) \subseteq \ker L_{n,\psi,\phi}$), `ker_adjoint_eq_polySubmodule_of_ker_eq`, and `ker_genWeightedCompDiffOp_monomial_symbol_iff` (`SelfAdjointnessKernel.lean`), which proves that $\ker L_{n,\psi,\phi} = \ker L^*_{n,\psi,\phi} = \mathbb{P}_{m-1}(\mathbb{C})$ holds if and only if $\sum_{k=1}^{\min(n,j)} c_k a_k j^{\underline{k}} c_0^{j-k} \ne 0$ for all $j \ge m$.

---

### 4. Non-Constancy Hypothesis on $\phi$ in Single-Term Kernel Characterizations

- **Source location (`arXiv:2308.13197v1`)**:
  Corollary 3.1 (`main.tex` lines 672–674, proof lines 679–722) and Corollary 3.2 (lines 676–678).
- **Note**:
  The statements of Corollaries 3.1 and 3.2 assume only that $\phi$ is an analytic self-map of $\mathbb{D}$ and $\psi \not\equiv 0$ such that $D_{n,\psi,\phi}$ is bounded and $\mathcal{C}_{\mu,\eta}$-symmetric, concluding $\ker D_{n,\psi,\phi} = \ker D^*_{n,\psi,\phi} = \mathbb{P}_{n-1}(\mathbb{C})$. In the proof (lines 684 and 689), however, the authors assume $c = \phi'(0) \ne 0$ so that $\phi(\mathbb{D})$ is open by the open mapping theorem and the identity theorem applies. When $c = 0$, $\phi \equiv b \in \mathbb{D}$ is a valid constant analytic self-map producing a nonzero bounded $\mathcal{C}_{\mu,\eta}$-symmetric operator $\psi(z) = a z^n / (1 - \eta b z)^{n + \alpha + 2}$ ($a \ne 0$), and $(D_{n,\psi,\phi} f)(z) = \psi(z) f^{(n)}(b)$ vanishes on every function with $f^{(n)}(b) = 0$ (for example $z^2 \in \ker D_{1,z,0} \setminus \mathbb{P}_0(\mathbb{C})$ when $b = 0$).
- **Lean counterexample**:
  `Papers.arxiv_2308_13197.counterexample_cor_3_1_const_symbol` (`Papers/arxiv_2308_13197/SourceErrataCounterexamples.lean`).
- **Amended Lean statements**:
  `ker_weightedCompDiffOp_eq_polySubmodule`, `ker_weightedCompDiffOp_and_adjoint_eq_polySubmodule`, and `ker_weightedCompDiffOp_one_and_adjoint_eq_span_const` (`SelfAdjointnessKernel.lean`), which include `IsNonConstantOnDisk φ`.

---

### 5. Joint Inconsistency of Non-Constant $\phi$ and $\phi'(0) = 0$ under $\mathcal{C}_1$-Symmetry in Section 4

- **Source location (`arXiv:2308.13197v1`)**:
  Theorem 4.2 (`main.tex` lines 741–750, citing Han and Wang, *Complex Anal. Oper. Theory* 15:89, 2021).
- **Note**:
  Lines 741–750 state the spectral dichotomy $\sigma(D_{n,\psi,\phi}) = \{0\} \cup \{\psi^{(n)}(a_0)\}$ (when $\psi^{(n)}(a_0) \ne 0$, where $a_0 = \phi(0)$) versus $\{0\}$ under the simultaneous assumptions that $\psi \not\equiv 0$, $\phi$ is a *non-constant* analytic self-map of $\mathbb{D}$, $\phi'(0) = 0$, and $D_{n,\psi,\phi}$ is bounded and $\mathcal{C}_1$-symmetric on $\mathcal{A}^2(\mathbb{D})$. However, $\mathcal{C}_{\mu,\eta}$-symmetry of $D_{n,\psi,\phi}$ with $\psi \not\equiv 0$ forces $\phi(z) = \phi(0) + \phi'(0) z / (1 - \eta \phi(0) z)$ on $\mathbb{D}$ (`eq_const_of_isCSymmetric_of_deriv_zero`), so $\phi'(0) = 0$ implies $\phi(z) = \phi(0)$ for all $z \in \mathbb{D}$, making the conjunction with non-constancy of $\phi$ uninhabited. Removing the unintended non-constancy assumption yields the genuine rank-one operator $D_{n,\psi,\phi} f = f^{(n)}(\phi(0))\,\psi$ and its two-branch spectrum for all $\alpha > -1$ and unimodular $\mu, \eta$ without needing compactness.
- **Lean vacuity proof**:
  `Papers.arxiv_2308_13197.vacuity_section_4_nonconstant_and_deriv_zero` (`Papers/arxiv_2308_13197/SourceErrataCounterexamples.lean`).
- **Amended Lean statements and non-degenerate witness**:
  `spectrum_weightedCompDiffOp_of_deriv_zero`, `spectrum_weightedCompDiffOp_bergman_c1_of_deriv_zero`, and `exists_nondegenerate_rankOne_spectrum_weightedCompDiffOp` (`SpectralTheory.lean`).

## Source & Attribution

- **Title**: *Generalized weighted composition-differentiation operators on weighted Bergman spaces*
- **Author(s)**: Molla Basir Ahamed, Taimur Rahman
- **Copyright**: Copyright © 2023 Molla Basir Ahamed, Taimur Rahman (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2308.13197 (`arXiv:2308.13197v1`); arXiv math.CV (2023-08-25)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` form an AI-generated mathematical formalization adapted from `arXiv:2308.13197v1`. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

For every weight parameter $\alpha > -1$, this formalization constructs the probability-normalized weighted Bergman Hilbert space $\mathcal{A}^2_\alpha(\mathbb{D})$ (`WeightedBergmanHilbert α`) of holomorphic $L^2(\mathrm{d}A_\alpha)$ functions on the open unit disc `Metric.ball (0 : ℂ) 1` with measure $\mathrm{d}A_\alpha(z) = (\alpha + 1)(1 - |z|^2)^\alpha\,\mathrm{d}A(z)$, its normalized monomial Hilbert basis $\gamma_n(z) = \sqrt{\Gamma(n + \alpha + 2)/(n!\,\Gamma(\alpha + 2))}\,z^n$ (`orthonormalBasis α`), point-evaluation and $n$-th derivative reproducing kernels $K_w$ (`reproducingKernel`) and $K^{[n]}_w$ (`derivReproducingKernel`), isometric conjugations $(\mathcal{C}_{\mu,\eta} f)(z) = \mu\,\overline{f(\overline{\eta z})}$ (`weightedBergmanConj`), bounded weighted composition-differentiation operators $(D_{n,\psi,\phi} f)(z) = \psi(z) f^{(n)}(\phi(z))$ (`weightedCompDiffOp`), and generalized finite sums $L_{n,\psi,\phi} = \sum_{k=1}^n c_k D_{k,\psi_k,\phi}$ (`genWeightedCompDiffOp`).

All single-term results in Sections 1–4 of `arXiv:2308.13197v1` are proved in full generality across all weights $\alpha > -1$ and differentiation orders $n$:

- Reproducing-kernel adjoint identities for $D_{n,\psi,\phi}$ and $L_{n,\psi,\phi}$ (Lemmas 2.1 and 2.2), together with Remark 1.1 (i)–(iii) and compact-image boundedness criteria.
- Necessary and sufficient linear-fractional symbol characterizations for $\mathcal{C}_{\mu,\eta}$-symmetry and self-adjointness of $D_{n,\psi,\phi}$ for all $n \in \mathbb{N}$ and at $n = 1$ (Corollaries 2.1, 2.2, 2.5, and 2.6), plus normality of origin-fixing $\mathcal{C}_{\mu,\eta}$-symmetric $D_{n,\psi,\phi}$ (Corollaries 2.3 and 2.4).
- Exact polynomial kernel equalities $\ker D_{n,\psi,\phi} = \ker D^*_{n,\psi,\phi} = \mathbb{P}_{n-1}(\mathbb{C})$ for non-constant self-maps $\phi$ (Corollaries 3.1 and 3.2).
- Compact and rank-one spectral characterizations for $D_{n,\psi,\phi}$ when $\phi(0) = 0$ and when $\phi'(0) = 0$ (Theorems 4.1 and 4.2, and Corollary 4.1).

For multi-term sums $L_{n,\psi,\phi}$ ($n \ge 2$) and degenerate constant self-maps, `arXiv:2308.13197v1` contains five statement discrepancies where proof steps pass termwise through an $n$-term sum without ruling out cross-term cancellation, overlook vanishing modal combinations, omit non-constancy of $\phi$ in the open-mapping step, or combine $\mathcal{C}_1$-symmetry with both non-constancy of $\phi$ and $\phi'(0) = 0$. In each case, this formalization provides:

1. The exact reproducing-kernel equivalences and unconditional sufficiency theorems (Theorems 2.1 and 2.3), plus sharp componentwise and monomial-symbol characterizations (Theorems 2.2, 3.1, and 4.3) and the repaired $\phi'(0) = 0$ rank-one spectral dichotomy (Theorem 4.2).
2. Concrete non-degenerate multi-term and rank-one witnesses on `WeightedBergmanHilbert α` for every $\alpha > -1$.
3. Explicit, unconditionally verified counterexamples on `WeightedBergmanHilbert 0` ($\mathcal{A}^2_0(\mathbb{D})$) in `SourceErrataCounterexamples.lean`, documented in `## Formalization Notes`.

## Module Overview & Source Correspondence

All declarations reside in `namespace Papers.arxiv_2308_13197` and are re-exported by `Papers/arxiv_2308_13197.lean`.

| Module | Source section (`main.tex`, `arXiv:2308.13197v1`) | Key Lean declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2308_13197/WeightedBergmanOperators.lean` | Section 1 (lines 255–301): $\mathcal{A}^2_\alpha(\mathbb{D})$, $K_w$, Remark 1.1; Section 2 (lines 302–350): $K^{[n]}_w$, $\gamma_n$, $\mathcal{C}_{\mu,\eta}$, Lemma 2.1, Lemma 2.2 | `normalizedBergmanMeasure`, `WeightedBergmanHilbert`, `monomial`, `pochhammerWeight`, `orthonormalBasis`, `reproducingKernel`, `derivReproducingKernel`, `inner_reproducingKernel`, `inner_derivReproducingKernel`, `weightedBergmanConj`, `isConjugation_weightedBergmanConj`, `weightedCompDiffFun_zero`, `weightedCompDiffFun_one_const_one`, `weightedCompDiffFun_one_deriv`, `weightedCompDiffOp`, `genWeightedCompDiffOp`, `adjoint_weightedCompDiffOp_reproducingKernel`, `adjoint_genWeightedCompDiffOp_reproducingKernel` |
| `Papers/arxiv_2308_13197/ComplexSymmetryNormality.lean` | Section 2 (lines 351–505): Theorem 2.1, Corollary 2.1, Corollary 2.2, Theorem 2.2, Corollary 2.3, Corollary 2.4 | `weightedCompDiffOp_isCSymmetric_iff`, `weightedCompDiffOp_one_isCSymmetric_iff`, `genWeightedCompDiffOp_isCSymmetric_iff_kernel`, `genWeightedCompDiffOp_isCSymmetric_of_symbol`, `genWeightedCompDiffOp_isCSymmetric_componentwise_iff`, `genWeightedCompDiffOp_isStarNormal_of_monomial_symbol`, `genWeightedCompDiffOp_isStarNormal_of_componentwise_isCSymmetric`, `weightedCompDiffOp_isStarNormal_of_apply_zero_eq_zero`, `weightedCompDiffOp_one_isStarNormal_of_apply_zero_eq_zero`, `exists_nondegenerate_csymmetric_genWeightedCompDiffOp` |
| `Papers/arxiv_2308_13197/SelfAdjointnessKernel.lean` | Section 2 (lines 506–616): Theorem 2.3, Corollary 2.5, Corollary 2.6; Section 3 (lines 617–722): Theorem 3.1, Corollary 3.1, Corollary 3.2 | `weightedCompDiffOp_isSelfAdjoint_iff`, `weightedCompDiffOp_one_isSelfAdjoint_iff`, `genWeightedCompDiffOp_isSelfAdjoint_iff_kernel`, `genWeightedCompDiffOp_isSelfAdjoint_of_symbol`, `genWeightedCompDiffOp_isSelfAdjoint_componentwise_iff`, `polySubmodule`, `IsNonConstantOnDisk`, `minNonzeroOrder`, `ker_weightedCompDiffOp_and_adjoint_eq_polySubmodule`, `ker_weightedCompDiffOp_one_and_adjoint_eq_span_const`, `polySubmodule_le_ker_genWeightedCompDiffOp`, `ker_genWeightedCompDiffOp_monomial_symbol_iff`, `exists_nondegenerate_selfAdjoint_genWeightedCompDiffOp` |
| `Papers/arxiv_2308_13197/SpectralTheory.lean` | Section 4 (lines 723–866): Theorem 4.1 ($\phi(0)=0$), Theorem 4.2 ($\phi'(0)=0$), Theorem 4.3, Corollary 4.1, plus concrete compactness criteria | `isCompactOperator_weightedCompDiffOp_monomial_symbol`, `isCompactOperator_genWeightedCompDiffOp_monomial_symbol`, `hasEigenvector_monomial_genWeightedCompDiffOp`, `spectrum_genWeightedCompDiffOp_of_monomial_symbol`, `spectrum_genWeightedCompDiffOp_of_componentwise_isCSymmetric`, `spectrum_weightedCompDiffOp_of_apply_zero_eq_zero`, `spectrum_weightedCompDiffOp_bergman_c1`, `spectrum_weightedCompDiffOp_of_deriv_zero`, `spectrum_weightedCompDiffOp_bergman_c1_of_deriv_zero`, `exists_nondegenerate_compact_spectrum_genWeightedCompDiffOp`, `exists_nondegenerate_rankOne_spectrum_weightedCompDiffOp` |
| `Papers/arxiv_2308_13197/SourceErrataCounterexamples.lean` | Sharpness boundaries and concrete counterexamples on $\mathcal{A}^2_0(\mathbb{D})$ (`## Formalization Notes`) | `counterexample_multiTerm_csymmetric_selfAdjoint_spectrum`, `counterexample_thm_2_2_not_isStarNormal`, `counterexample_thm_3_1_monomial_cancellation`, `counterexample_cor_3_1_const_symbol`, `vacuity_section_4_nonconstant_and_deriv_zero` |
