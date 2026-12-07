# Formalization of `arxiv-2308.11330`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

**Paper**: Nabin Kumar Sahu and Vishesh Kumar, *Dynamical Representation of Frames in Tensor Product of Hardy Spaces*, `arXiv:2308.11330v1` (`main.tex`).

## Formalization Notes

Source: Nabin Kumar Sahu and Vishesh Kumar, *Dynamical Representation of Frames in Tensor Product of Hardy Spaces*, `main.tex`.

Every mathematical error identified in Section 3 of `main.tex` is documented below: (1) exact source location, (2) mathematical counterexample and root cause, (3) compiling Lean 4 disproof satisfying all remaining original hypotheses, and (4) sharp amended Lean theorem.

---

### Note 1 — Coefficient Unitary Basis Subscript Typo (Section 3.1)

1. **Source location**: `main.tex:237`:
   > "the operator $\theta : H_{1}^{2}(\mathbb{D}_1) \otimes H_{2}^{2}(\mathbb{D}_2) \to l^2(\mathbb{N}) \otimes l^2(\mathbb{N})$ defined by $\theta (z^n \otimes \omega^m) = \delta_{n+1} \otimes \sigma_{n+1}$ for $n,m = 0,1,2,3,\dots$ is a unitary operator"
2. **Counterexample**: Writing $\sigma_{n+1}$ instead of $\sigma_{m+1}$ makes the basis assignment independent of $m$, sending both $z^0 \otimes \omega^0 = 1 \otimes 1$ and $z^0 \otimes \omega^1 = 1 \otimes \omega$ to the same vector $\delta_1 \otimes \sigma_1$, so it cannot extend to an injective or unitary operator.
3. **Lean 4 counterexample and formalization**:
   - `Papers.arxiv_2308_11330.not_injective_literal_theta_basis` in `Papers/arxiv_2308_11330/TensorCarleson.lean`.
4. **Sharp amended theorem**:
   - `Papers.arxiv_2308_11330.hardyTensorLpTwoEquiv` and `Papers.arxiv_2308_11330.hardyTensorLpTwoEquiv_tmul_hardyBasis` in `Papers/arxiv_2308_11330/TensorCarleson.lean`, establishing the isometric equivalence $\theta(z^n \otimes \omega^m) = \delta_n \otimes \sigma_m$.

---

### Note 2 — Scalar-Product Carleson Definition 3.1, Eq. (2) Exponent Typo, and Theorem 3 (Section 3.1)

1. **Source location**:
   - `main.tex:239-243` (Definition 3.1, Eq. (1)):
     $$\inf_{n,m \in \mathbb{N}} \prod_{(k,l) \neq (n,m)} \frac{\lvert \lambda_k \gamma_l - \lambda_n \gamma_m \rvert}{\lvert 1 - \overline{\lambda_k \gamma_l} \lambda_n \gamma_m \rvert} > 0.$$
   - `main.tex:252` (Eq. (2)):
     $$\varphi_{\Lambda}(f \otimes g) = \{ f(\lambda_k) \sqrt{1 - \lvert \lambda_k \rvert^2} \}_{k=1}^{\infty} \otimes \{ g(\gamma_l) \sqrt{1 - \lvert \gamma_l \rvert} \}_{l=1}^{\infty}$$
     (omitting the square on $\lvert \gamma_l \rvert$, whereas `main.tex:340, 367-427` consistently use $\sqrt{1 - \lvert \gamma_l \rvert^2}$).
   - `main.tex:258-261` (Theorem 3, which also writes the row-punctured subscript $(l \neq m)$ in the infinite product, and at `main.tex:260` states "$f(\lambda_k) g(\gamma_l) = z_k \omega_l, f \otimes g$ are bounded analytic in $\mathbb{D}_1 \otimes \mathbb{D}_2$ is solvable for arbitrary $z_k \omega_l$" without explicitly stating boundedness of $z, \omega$).
2. **Counterexample**:
   - **Universal impossibility of Eq. (1) and the $(l \neq m)$ variant**: Let $\{\lambda_k\} \subset \mathbb{D}$ and $\{\gamma_l\} \subset \mathbb{D}$ be *any* sequences in the open unit disc. Fixing $n = 0, m = 0$, every scalar product $w_l = \lambda_0 \gamma_l$ ($l \ge 1$) satisfies $\lvert w_l \rvert = \lvert \lambda_0 \rvert \lvert \gamma_l \rvert \le \lvert \lambda_0 \rvert < 1$. Hence $1 - \rho(w_l, \lambda_0 \gamma_0)^2 = \frac{(1 - \lvert w_l \rvert^2)(1 - \lvert \lambda_0 \gamma_0 \rvert^2)}{\lvert 1 - \overline{\lambda_0 \gamma_0} w_l \rvert^2} \ge \frac{(1 - \lvert \lambda_0 \rvert^2)(1 - \lvert \lambda_0 \gamma_0 \rvert^2)}{4} > 0$ uniformly in $l \ge 1$, bounding infinitely many factors $(0, l)$ strictly away from $1$ so the infinite product cannot converge to a positive lower bound $\delta > 0$. Thus **no** pair of sequences in $\mathbb{D} \times \mathbb{D}$ satisfies literal Definition 3.1 or the $(l \neq m)$ product condition.
   - **Refutation of literal Theorem 3**: Taking the dyadic-type Blaschke sequences $\lambda_k = \gamma_k = 1 - 8^{-(k+1)} \in \mathbb{D}$ (`Complex.dyadicBlaschkeSeq`), both factor sequences are uniformly Blaschke separated; consequently, factorized $H^\infty(\mathbb{D})$ interpolation $f(\lambda_k) g(\gamma_l) = z_k \omega_l$ is solvable for all bounded sequences $z, \omega \in \ell^\infty(\mathbb{N})$ and the completed tensor weighted evaluation operator $\varphi_\Lambda : H^2(\mathbb{D}) \mathbin{\hat{\otimes}} H^2(\mathbb{D}) \to \ell^2(\mathbb{N}) \mathbin{\hat{\otimes}} \ell^2(\mathbb{N})$ (with $\sqrt{1 - \lvert \gamma_l \rvert^2}$) is well-defined, bounded, and surjective, yet both literal scalar-product Carleson conditions fail.
3. **Lean 4 counterexample and formalization**:
   - `Papers.arxiv_2308_11330.not_isScalarProductCarlesonSeq` (`Papers/arxiv_2308_11330/TensorCarleson.lean`)
   - `Papers.arxiv_2308_11330.not_isRowPuncturedScalarCarlesonSeq` (`Papers/arxiv_2308_11330/TensorCarleson.lean`)
   - `Papers.arxiv_2308_11330.not_literal_theorem3_iff` (`Papers/arxiv_2308_11330/TensorCarleson.lean`)
4. **Sharp amended definitions and theorems**:
   - `Papers.arxiv_2308_11330.IsTensorCarlesonSeq` (`Complex.IsUniformlySeparatedSeq lam ∧ Complex.IsUniformlySeparatedSeq gam`) and its combined 2D Blaschke product equivalence `Papers.arxiv_2308_11330.isTensorCarlesonSeq_iff_exists_prod_tprod_ge` (`Papers/arxiv_2308_11330/TensorCarleson.lean`), replacing single-disc scalar multiplication $\lambda_k \gamma_l \in \mathbb{D}$ with the bidisc product of 1D Blaschke products $\inf_{n,m} (\prod_{k \neq n} \rho(\lambda_k, \lambda_n))(\prod_{l \neq m} \rho(\gamma_l, \gamma_m)) > 0$.
   - `Papers.arxiv_2308_11330.pureTensorWeightedEval`, `Papers.arxiv_2308_11330.tensorWeightedEvalCLM`, `Papers.arxiv_2308_11330.surjective_tensorWeightedEvalCLM`, `Papers.arxiv_2308_11330.isTensorCarlesonSeq_iff_factorized_hInfty_interpolation` (explicitly incorporating the boundedness hypotheses `∃ B₁, ∀ k, ‖z k‖ ≤ B₁` and `∃ B₂, ∀ l, ‖w l‖ ≤ B₂` omitted in `main.tex:260` and mathematically necessary for $f, g \in H^\infty(\mathbb{D})$), `Papers.arxiv_2308_11330.isTensorCarlesonSeq_iff_isRieszSequence_tmul_reproducingKernel`, and `Papers.arxiv_2308_11330.isTensorCarlesonSeq_iff_exists_surjective_tensorWeightedEvalCLM` (`Papers/arxiv_2308_11330/TensorCarleson.lean`).

---

### Note 3 — Distinctness of Scalar Products and Exponential Separation Criterion (Theorem 4, Section 3.1)

1. **Source location**: `main.tex:263-313` (Theorem 4 and Eq. (3)):
   > "Let $\{\lambda_k\}_{k=1}^\infty \subset \mathbb{D}_1$ and $\{\gamma_l\}_{l=1}^\infty \subset \mathbb{D}_2$ be a sequence of distinct numbers and $\{\lambda_k\}_{k=1}^\infty \cap \{\gamma_l\}_{l=1}^\infty = \emptyset$ then $\{\lambda_k\}_{k=1}^\infty \otimes \{\gamma_l\}_{l=1}^\infty \subset \mathbb{D}_1 \otimes \mathbb{D}_2$ is also sequence of distinct numbers. If $\exists c \in (0, 1)$ such that $\frac{1 - \lvert \lambda_k \gamma_{l+1} \rvert}{1 - \lvert \lambda_k \gamma_l \rvert} \le c < 1, \forall k, l \in \mathbb{N}$ then $\{\lambda_k\}_{k=1}^\infty \otimes \{\lambda_l\}_{l=1}^\infty$ satisfies the carleson condition. If $\{\lambda_k\}_{k=1}^\infty \otimes \{\gamma_l\}_{l=1}^\infty$ is positive and increasing then condition (3) is also necessary..."
   (Note that `main.tex:268` prints the subscript typo $\{\lambda_k\}_{k=1}^\infty \otimes \{\lambda_l\}_{l=1}^\infty$, repeating $\lambda_l$ in place of $\gamma_l$, whereas `main.tex:303` writes $\gamma_l$.)
2. **Counterexamples**:
   - **(3a) Scalar-product distinctness fails**: Define $\lambda_k = 2^{-(k+1)} \in \mathbb{D}$ and $\gamma_0 = 2/3, \gamma_{l+1} = 3^{-(l+1)} \in \mathbb{D}$. Both $\lambda$ and $\gamma$ are injective sequences in $\mathbb{D}$ with disjoint ranges (since $2^{k+1} \neq 3^{l+1}$ and $2^{-(k+1)} \le 1/2 < 2/3$), yet $\lambda_1 \gamma_0 = \frac{1}{4} \cdot \frac{2}{3} = \frac{1}{6} = \frac{1}{2} \cdot \frac{1}{3} = \lambda_0 \gamma_1$.
   - **(3b) Literal Condition (3) is vacuously unsatisfiable on $\mathbb{D} \times \mathbb{D}$**: If $\frac{1 - \lvert \lambda_0 \gamma_{l+1} \rvert}{1 - \lvert \lambda_0 \gamma_l \rvert} \le c < 1$ held for all $l \in \mathbb{N}$, induction would force $1 - \lvert \lambda_0 \gamma_l \rvert \le c^l (1 - \lvert \lambda_0 \gamma_0 \rvert) \to 0$ as $l \to \infty$, contradicting $1 - \lvert \lambda_0 \gamma_l \rvert \ge 1 - \lvert \lambda_0 \rvert > 0$.
   - **(3c) Literal necessity fails on disjoint positive strictly increasing sequences**: The positive strictly increasing sequences $r_k = 1 - 2^{-(k+1)}$ and $s_l = 1 - 3^{-(l+1)}$ in $(0, 1)$ have disjoint ranges ($\{r_k\} \cap \{s_l\} = \emptyset$ since $2^{k+1} \neq 3^{l+1}$) and satisfy the repaired tensor Carleson condition (`IsTensorCarlesonSeq`), yet fail literal Condition (3) for every $c \in (0, 1)$ (moreover, the proof's lexicographic ordering $\lambda_1 \gamma_1 < \lambda_1 \gamma_2 < \dots < \lambda_2 \gamma_1$ on `main.tex:303` is incompatible with $\lvert \lambda_1 \gamma_l \rvert \to 1$, and `main.tex:301` omits the outer product over infinitely many $k \in \mathbb{N}$).
3. **Lean 4 counterexample and formalization**:
   - `Papers.arxiv_2308_11330.exists_injective_disjoint_not_injective_mul` (`Papers/arxiv_2308_11330/TensorCarleson.lean`)
   - `Papers.arxiv_2308_11330.not_exists_literal_product_ratio_le` (`Papers/arxiv_2308_11330/TensorCarleson.lean`)
   - `Papers.arxiv_2308_11330.exists_pos_strictMono_isTensorCarlesonSeq_not_literal_ratio` (`Papers/arxiv_2308_11330/TensorCarleson.lean`)
4. **Sharp amended theorems**:
   - Cartesian pair injectivity (requiring no disjointness): `Papers.arxiv_2308_11330.injective_prod_of_injective` (`Papers/arxiv_2308_11330/TensorCarleson.lean`).
   - Factorwise Hayman–Newman sufficiency (repairing the `main.tex:268` $\lambda_l \to \gamma_l$ subscript typo to `(lam, gam)`): `Papers.arxiv_2308_11330.isTensorCarlesonSeq_of_one_sub_norm_succ_div_le` and `Papers.arxiv_2308_11330.isTensorCarlesonSeq_of_one_sub_norm_succ_div_le_same` (`Papers/arxiv_2308_11330/TensorCarleson.lean`).
   - Factorwise Hayman–Newman necessity and equivalence for strictly increasing radial sequences in $[0, 1)$: `Papers.arxiv_2308_11330.isTensorCarlesonSeq_ofReal_iff_exists_one_sub_succ_div_le` (`Papers/arxiv_2308_11330/TensorCarleson.lean`).

---

### Note 4 — Dynamical Tensor Frame Characterization (Theorem 5, Section 3.2)

1. **Source location**: `main.tex:351-355` (Theorem 5):
   > "Let $\{\lambda_k\}_{k=1}^\infty \subset \mathbb{D}_1, \{\gamma_l\}_{l=1}^\infty \subset \mathbb{D}_2$ and assume that $\{\sqrt{1 - \lvert \lambda_k \rvert^2}\}_{k=1}^\infty \in l^2(\mathbb{N}), \{\sqrt{1 - \lvert \gamma_l \rvert^2}\}_{l=1}^\infty \in l^2(\mathbb{N})$. Then the sequence $\{T_1^n h_1\}_{n=0}^\infty \otimes \{T_2^m h_2\}_{m=0}^\infty$ defined by (5) and (6) is a frame for $\mathcal{H}_1 \otimes \mathcal{H}_2$ if and only if $\{\lambda_k\}_{k=1}^\infty \otimes \{\gamma_l\}_{l=1}^\infty$ satisfies the Carleson condition."
2. **Counterexample**: Let $\mathcal{H}_1 = \mathcal{H}_2 = H^2(\mathbb{D})$ (`TauCeti.HardySpace`) with orthonormal basis $\{z^k\}_{k=0}^\infty$ (`TauCeti.hardyBasis`), $\lambda_k = \gamma_k = 1 - 8^{-(k+1)} \in \mathbb{D}$ (`Complex.dyadicBlaschkeSeq`), and diagonal operators $T_1, T_2$ with $T_1 e_k = \lambda_k e_k$, $T_2 d_l = \gamma_l d_l$. Then $\{\sqrt{1 - \lvert \lambda_k \rvert^2}\}_{k=0}^\infty \in \ell^2(\mathbb{N})$, $\{\sqrt{1 - \lvert \gamma_l \rvert^2}\}_{l=0}^\infty \in \ell^2(\mathbb{N})$, and $\{T_1^n h_1 \otimes T_2^m h_2\}_{(n,m) \in \mathbb{N}^2}$ **is** a Hilbert frame for $\mathcal{H}_1 \mathbin{\hat{\otimes}} \mathcal{H}_2$, whereas literal Definition 3.1 (`IsScalarProductCarlesonSeq` and `IsRowPuncturedScalarCarlesonSeq`) is false. Indeed, the authors' own calculation in `main.tex:362-430` factors $\langle V(a \otimes b), e_k \otimes d_l \rangle = f(\lambda_k)\sqrt{1 - \lvert \lambda_k \rvert^2} \cdot g(\gamma_l)\sqrt{1 - \lvert \gamma_l \rvert^2}$ separately in the two factors rather than evaluating at $\lambda_k \gamma_l$.
3. **Lean 4 counterexample and formalization**:
   - `Papers.arxiv_2308_11330.exists_dynamical_tensor_frame_not_literal_carleson` (`Papers/arxiv_2308_11330/DynamicalTensorFrame.lean`)
   - `Papers.arxiv_2308_11330.not_literal_theorem5_iff` (`Papers/arxiv_2308_11330/DynamicalTensorFrame.lean`)
4. **Sharp amended theorems**:
   - `Papers.arxiv_2308_11330.exists_isHilbertFrame_tmul_pow_dynamicalGenerator_iff` (`Papers/arxiv_2308_11330/DynamicalTensorFrame.lean`), proving with 1-to-1 binders that $\{T_1^n h_1 \otimes T_2^m h_2\}_{(n,m) \in \mathbb{N}^2}$ is a Hilbert frame for $\mathcal{H}_1 \mathbin{\hat{\otimes}} \mathcal{H}_2$ if and only if `IsTensorCarlesonSeq lam gam` holds (i.e., both $\lambda$ and $\gamma$ are uniformly Blaschke separated in $\mathbb{D}$).
   - Equivalent combined 2D Blaschke product form `Papers.arxiv_2308_11330.exists_isHilbertFrame_tmul_pow_dynamicalGenerator_iff_prod_tprod`, diagonal-operator specialization `Papers.arxiv_2308_11330.exists_isHilbertFrame_tmul_pow_basisDiagonalCLM_iff`, and $\ell^2(\mathbb{N})$ specialization `Papers.arxiv_2308_11330.exists_isHilbertFrame_tmul_pow_stdLpBasis_iff` (`Papers/arxiv_2308_11330/DynamicalTensorFrame.lean`).

## Source & Attribution

- **Title**: *Dynamical Representation of Frames in Tensor Product of Hardy Spaces*
- **Author(s)**: Nabin Kumar Sahu, Vishesh Kumar
- **Copyright**: Copyright © 2023 Nabin Kumar Sahu, Vishesh Kumar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2308.11330v1 (`arXiv:2308.11330v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Canonical Carriers

This package provides a complete, `sorry`-free Lean 4 formalization of `arXiv:2308.11330v1` using only standard Lean axioms across the modules in `Papers/arxiv_2308_11330/`.

All mathematical objects are modeled on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers without proxy structures, stripped `Type*` surrogates, or domain-narrowing convenience assumptions:

- **Completed Hilbert tensor products**: `HilbertTensor ℂ H₁ H₂` (`PaperLib.Analysis.LocallyCompactQuantumGroups.HilbertTensor.Basic`) and tensor frame/Riesz theory (`PaperLib.Analysis.SeipSamplingInterpolation.TensorFrame`).
- **Hardy Hilbert space $H^2(\mathbb{D})$ & Szegő reproducing kernels**: `TauCeti.HardySpace`, `TauCeti.hardyBasis`, `TauCeti.HardySpace.diskFunction`, and `NormedSpace.normalize (TauCeti.HardySpace.reproducingKernel w)` (`TauCeti.Analysis.Fourier.Hardy.*`).
- **Bounded analytic functions $H^\infty(\mathbb{D})$, Carleson & Blaschke separation, Shapiro–Shields, and 1D dynamical frames**: `Complex.IsBoundedHolomorphicOn`, `Complex.IsUniformlySeparatedSeq`, `Complex.IsCarlesonSeq`, `TauCeti.HardySpace.weightedEvalSeq`, `TauCeti.HardySpace.weightedEvalCLM`, and `InnerProductSpace.exists_isHilbertFrame_pow_tsum_iff_isUniformlySeparatedSeq` (`PaperLib.Analysis.Complex.BlochCarleson.{CarlesonSeparation,ShapiroShields}`).

## Module Structure & Source Correspondence

| Source section / item (`main.tex`) | Lean module | Primary declarations (`Papers.arxiv_2308_11330`) |
|:--- |:--- |:--- |
| Section 1, Theorem 1 (`L95-97`, Christensen–Hasannasab–Philipp) | `DynamicalTensorFrame.lean` (+ `PaperLib` `ShapiroShields.lean`) | `dynamicalGenerator`, `exists_isHilbertFrame_pow_dynamicalGenerator_iff`, `hasSum_pow_dynamicalGenerator_and_isHilbertFrame_iff` |
| Section 1, Bourouihiya / Khosravi–Asgari tensor frames (`L100-101`) | `PaperLib` `SeipSamplingInterpolation/TensorFrame.lean` | `InnerProductSpace.IsHilbertFrame.tmul`, `InnerProductSpace.exists_isHilbertFrame_tmul_iff` |
| Section 2, Example 1 (`L112-123`, rescaled non-Bessel sequence) | `IterativeRepresentation.lean` | `rescaledSeq`, `rescaledEnd`, `pow_rescaledEnd_spanElem_zero`, `ofReal_sixteen_mul_le_tsum_rescaledSeq`, `not_exists_isBesselFamily_tmul_rescaledSeq_diag`, `continuous_map_rescaledEnd_iff`, `rescaledSeq_stdLpBasis_nonvacuity` |
| Section 2, Example 2 (`L130-143`, adjacent basis sums & isometric shift) | `IterativeRepresentation.lean` | `adjacentBasisSum`, `linearIndependent_tmul_adjacentBasisSum_diag`, `dense_span_tmul_adjacentBasisSum`, `isBesselFamily_tmul_adjacentBasisSum`, `not_exists_isHilbertFrame_tmul_adjacentBasisSum`, `adjacentSpanShift`, `isometry_map_adjacentSpanShift` |
| Section 2, Synthesis operator $V$ & Theorem 2 (`L145-212`) | `IterativeRepresentation.lean` | `tensorSynthesisDomain`, `tensorSynthesis`, `tensorSynthesisKernel`, `pairRightShift_mem_tensorSynthesisDomain`, `pairRightShift_mem_tensorSynthesisKernel`, `memℓp_infty_norm_tmul_succ_div`, `continuous_map_iff_finsupp_tmul_bound`, `continuous_map_iff_tensorSynthesis_pairRightShift_bound`, `tensorSynthesis_stdLpBasis_nonvacuity` |
| Section 3.1, $H^2(\mathbb{D}) \mathbin{\hat{\otimes}} H^2(\mathbb{D})$ & unitary $\theta$ (`L222-237`) | `TensorCarleson.lean` | `hardyTensorBasis`, `inner_tmul_hardySpace_eq_tsum_mul`, `hardyTensorLpTwoEquiv`, `hardyTensorLpTwoEquiv_tmul_hardyBasis`, `not_injective_literal_theta_basis` |
| Section 3.1, Definition 3.1 (`L239-247`) & Theorem 3 (`L249-261`) | `TensorCarleson.lean` | `IsScalarProductCarlesonSeq`, `IsRowPuncturedScalarCarlesonSeq`, `not_isScalarProductCarlesonSeq`, `not_isRowPuncturedScalarCarlesonSeq`, `IsTensorCarlesonSeq`, `isTensorCarlesonSeq_iff_exists_prod_tprod_ge`, `tensorWeightedEvalCLM`, `surjective_tensorWeightedEvalCLM`, `not_literal_theorem3_iff`, `isTensorCarlesonSeq_iff_factorized_hInfty_interpolation`, `isTensorCarlesonSeq_iff_isRieszSequence_tmul_reproducingKernel`, `isTensorCarlesonSeq_iff_exists_surjective_tensorWeightedEvalCLM` |
| Section 3.1, Theorem 4 (`L263-313`, exponential radial separation) | `TensorCarleson.lean` | `exists_injective_disjoint_not_injective_mul`, `not_exists_literal_product_ratio_le`, `exists_pos_strictMono_isTensorCarlesonSeq_not_literal_ratio`, `injective_prod_of_injective`, `isTensorCarlesonSeq_of_one_sub_norm_succ_div_le`, `isTensorCarlesonSeq_ofReal_iff_exists_one_sub_succ_div_le` |
| Section 3.2, Eqs. (5)–(7) & Theorem 5 (`L338-431`, dynamical tensor frames) | `DynamicalTensorFrame.lean` | `pow_dynamicalGenerator_eq_tsum`, `inner_tmul_basis_synthesisCLM_eq_weightedEvalSeq_mul`, `exists_dynamical_tensor_frame_not_literal_carleson`, `not_literal_theorem5_iff`, `exists_isHilbertFrame_tmul_pow_dynamicalGenerator_iff`, `exists_isHilbertFrame_tmul_pow_dynamicalGenerator_iff_prod_tprod`, `exists_isHilbertFrame_tmul_pow_basisDiagonalCLM_iff`, `exists_isHilbertFrame_tmul_pow_stdLpBasis_iff`, `hardyTensor_joint_dynamical_sampling_nonvacuity` |
