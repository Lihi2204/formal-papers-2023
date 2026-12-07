# Tail bounds for Multivariate Random Tensor Means

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Shih-Yu Chang, *Tail bounds for Multivariate Random Tensor Means* (`arXiv:2308.06478v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with all declarations isolated inside `namespace Papers.arxiv_2308_06478`.

## Source & Attribution

- **Title**: *Tail bounds for Multivariate Random Tensor Means*
- **Author(s)**: Shih-Yu Chang
- **Copyright**: Copyright © 2023 Shih-Yu Chang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2308.06478 (`arXiv:2308.06478v1`); arXiv math.PR (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the companion [Formalization Notes](#formalization-notes) section are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Notes

- **Complete coverage of compiled source (`arXiv:2308.06478v1`, `AHType_MultiArgu_v4.tex`)**: All definitions, examples, lemmas, propositions, theorems, and corollaries across Sections 2–7 (Definition 1, Examples 1–5, Lemmas 1–11, Theorems 1–6, and Corollary 1) are formalized under standard Lean axioms, without extra axioms or `sorry`.
- **Canonical carriers**: Even-order complex tensors $\mathcal{A} \in \mathbb{C}^{I_1 \times \dots \times I_N \times I_1 \times \dots \times I_N}$ under the order-$N$ Einstein product $\star_N$ are represented canonically as square matrices `Matrix (TensorIdx N I) (TensorIdx N I) ℂ` (`Matrix n n ℂ`), using Mathlib's Loewner order (`MatrixOrder`), `Matrix.PosDef`, `Matrix.PosSemidef`, continuous functional calculus (`CFC.sqrt`, `cfc Real.log`), `TauCeti`'s real matrix powers (`TauCeti.Analysis.Matrix.Rpow`), unitarily invariant seminorms (`TauCeti.UnitarilyInvariantSeminorm`), matrix exponential derivative and logarithm smoothness (`TauCeti.Analysis.Matrix.Exponential.{Log,Derivative}`), Ekeland's variational principle (`TauCeti.Topology.MetricSpace.Ekeland`), and `PaperLib`'s weighted geometric mean, Loewner power convexity, Kantorovich bounds, Hausdorff noncompactness, and Kakutani fixed-point theorem.
- **Verified statement repairs**: Eight mathematical discrepancies in `arXiv:2308.06478v1` (the unsymmetrized Thompson metric spectral formula, the constant representing function $g_\sigma \equiv 1$ in Lemma 2 and Theorem 1, the square-root representability hypothesis in Section 4, the threshold exponent $\mathcal{C}^{-1}$ vs. $\mathcal{C}^{-r}$ for $r > 1$, the stray extra factor in the third displayed inequality of Theorem 4, the contraction vs. expansion hypothesis in Lemma 10, and the swapped $\lambda_{\min}$/$\lambda_{\max}$ factors in Theorems 5 and 6) are documented in [Formalization Notes](#formalization-notes), each accompanied by a compiling `Fin 2` counterexample and a sharp repaired theorem.

## Section-to-Module Mapping

| Source Section (`arXiv:2308.06478v1`) | Source Items | Lean Module |
| :--- | :--- | :--- |
| Section 2 (Tensor Preliminaries) | Einstein product, Hermitian eigen-decomposition (Eq. 1), UI norms (Eq. 2), Definition 1 (RTT, Eqs. 3–4), Loewner Markov inequality | `Papers/arxiv_2308_06478/TensorPreliminaries.lean` |
| Section 3.1 (Thompson Metric) | Eq. (5), spectral/operator-norm characterizations | `Papers/arxiv_2308_06478/ThompsonMetric.lean` |
| Section 3.1 (Bivariate Means) | Bivariate Kubo–Ando axioms (Eq. 6), representing functions (Eqs. 7–8), p.m.i. property | `Papers/arxiv_2308_06478/BivariateMeans.lean` |
| Sections 3.1–3.2 (Multivariate & Deformed Means) | Multivariate Kubo–Ando axioms (Eqs. 9–10), Lemmas 1–2, Theorem 1, Examples 1–3 | `Papers/arxiv_2308_06478/OperatorMeans.lean` |
| Section 3.2 (Power & Karcher Means) | Bivariate power mean (Eq. 29), Examples 4–5 (Eqs. 30–33), power-to-Karcher limits, measurability | `Papers/arxiv_2308_06478/KarcherMean.lean` |
| Section 4 (Abstract Prederivative Framework) | Measures $\beta, \gamma$ (Eqs. 36–37), Lemma 5, abstract Lemma 4 (Ekeland–Kakutani), abstract Theorem 2 | `Papers/arxiv_2308_06478/PrederivativeImplicit.lean` |
| Section 4 (Karcher Mean Differentiability) | Square-root representability (Eq. 38), concrete Karcher map, partial Fréchet derivative invertibility | `Papers/arxiv_2308_06478/KarcherDifferentiability.lean` |
| Section 4 (Karcher Mean Regularity) | `HermUINorm`, concrete Lemmas 3–4 and Theorem 2 (operator and arbitrary definite UI norm), global $C^\infty$/real-analytic regularity and RTT continuity | `Papers/arxiv_2308_06478/KarcherRegularity.lean` |
| Section 7 (Kantorovich Constants & Lemmas) | Kantorovich constants, Lemmas 10–11 | `Papers/arxiv_2308_06478/KantorovichInequalities.lean` |
| Sections 5–7 (Deformed Mean Bounds & Theorem 6) | Lemmas 6–9, Theorem 6 (repaired reverse Kantorovich bounds) | `Papers/arxiv_2308_06478/DeformedMeanBounds.lean` |
| Sections 5–7 (Power & Karcher Tail Bounds) | Theorems 3–5, Corollary 1, counterexamples and repairs for Theorems 4–5, non-commuting witnesses | `Papers/arxiv_2308_06478/PowerKarcherTailBounds.lean` |

## Formalization Notes

All notes below refer strictly to the compiled source of `arXiv:2308.06478v1` (`AHType_MultiArgu_v4.tex`, Shih-Yu Chang, *Tail bounds for Multivariate Random Tensor Means*, 2023). Each numbered statement discrepancy is accompanied by a compiling Lean counterexample on positive definite $2 \times 2$ complex matrices satisfying all standing assumptions of the paper, together with the repaired theorem proved under standard Lean axioms inside `namespace Papers.arxiv_2308_06478`.

### Statement Discrepancies

### 1. Spectral formula for the Thompson metric (Section 3.1, Eq. 5)

- **Discrepancy**: Eq. (5) defines the Thompson metric simultaneously as
  $\lambda_{\max}(\log(\mathcal{X}^{-1/2} \star_N \mathcal{Y} \star_N \mathcal{X}^{-1/2}))$ and as
  $\log \max\{\alpha(\mathcal{X}/\mathcal{Y}), \alpha(\mathcal{Y}/\mathcal{X})\}$. When $\mathcal{Y} \prec \mathcal{X}$, the first expression is negative whereas the Thompson metric is strictly positive.
- **Counterexample**: `not_thompsonMetric_eq_eigMax_log_fin_two` (`Papers/arxiv_2308_06478/ThompsonMetric.lean`), taking $\mathcal{X} = e I_2$ and $\mathcal{Y} = I_2$, where $\lambda_{\max}(\log(\mathcal{X}^{-1/2}\mathcal{Y}\mathcal{X}^{-1/2})) = -1 < 1 = d_T(\mathcal{X}, \mathcal{Y})$.
- **Repaired statements**: `thompsonMetric_eq_max_eigMax_neg_eigMin_log` and `thompsonMetric_eq_l2_opNorm_log` (`ThompsonMetric.lean`), showing $d_T(\mathcal{X}, \mathcal{Y}) = \max\{\lambda_{\max}(L), -\lambda_{\min}(L)\} = \|L\|_2$ for $L = \log(\mathcal{X}^{-1/2}\mathcal{Y}\mathcal{X}^{-1/2})$.

### 2. Constant representing function $g_\sigma \equiv 1$ in Lemma 2 and Theorem 1 (Section 3.1)

- **Discrepancy**: The constant function $g_\sigma(x) \equiv 1$ satisfies the stated Kubo–Ando conditions (nonnegative operator monotone on $(0, \infty)$ with $g(1) = 1$) and induces the left-projection mean $\mathcal{X} \sigma \mathcal{Y} = \mathcal{X}$. For this representing function, $g_\sigma$ is not strictly increasing, so $d_T(\mathcal{X}\sigma\mathcal{A}, \mathcal{Y}\sigma\mathcal{A}) = d_T(\mathcal{X}, \mathcal{Y})$ (failing strict inequality in Lemma 2), and every positive definite $\mathcal{X}$ solves $\mathcal{X} = \mathfrak{M}(\mathcal{X}\sigma\mathcal{A}_1, \dots, \mathcal{X}\sigma\mathcal{A}_k)$ (failing uniqueness in Theorem 1 (I)).
- **Counterexamples**: `not_thompsonMetric_kuboAndoMean_const_one_lt_fin_two` and `not_unique_deformedMean_eq_const_one_fin_two` (`Papers/arxiv_2308_06478/OperatorMeans.lean`).
- **Repaired statements**: `thompsonMetric_kuboAndoMean_lt` and `existsUnique_posDef_deformedMean_eq` (`OperatorMeans.lean`) add the exact non-constancy hypothesis `IsNonConstantRepFun g` (which implies strict monotonicity on $(0, \infty)$ via `IsKuboAndoRepFun.strictMonoOn` in `BivariateMeans.lean`).

### 3. Square-root representability hypothesis on open neighborhoods (Section 4, Eq. 38; Lemmas 3–4 and Theorem 2)

- **Discrepancy**: Section 4 (Eq. 38) assumes an open neighborhood $D \subset S_{\mathrm{PD}}$ in which every distinct pair $\mathcal{X}', \mathcal{X}'' \in D$ admits $\mathcal{C}$ satisfying $\mathcal{X}' - \mathcal{X}'' = (\mathcal{X}'^{1/2} - \mathcal{X}''^{1/2})(\mathcal{X}'^{1/2} + \mathcal{X}''^{1/2} + \mathcal{C})$. Expanding the product shows this requires $(\mathcal{X}'^{1/2} - \mathcal{X}''^{1/2})\mathcal{C} = [\mathcal{X}'^{1/2}, \mathcal{X}''^{1/2}]$. Whenever $\mathcal{X}'^{1/2} - \mathcal{X}''^{1/2}$ has rank $1$ and does not commute with $\mathcal{X}'^{1/2}$, no such $\mathcal{C}$ exists; moreover, every open neighborhood of any $2 \times 2$ positive definite matrix contains such a pair, so the hypothesis cannot be satisfied on any open subset of $S_{\mathrm{PD}}$ in dimension $n \ge 2$.
- **Counterexamples**: `not_isSquareRootRepresentable_fin_two` and `exists_not_isSquareRootRepresentable_in_open_nhds_fin_two` (`Papers/arxiv_2308_06478/KarcherDifferentiability.lean`). (The commuting remark is verified in `isSquareRootRepresentable_of_commute`.)
- **Repaired statements**: `hasStrictPrederivAt_karcherMapHerm`, `karcherMap_strictPrederiv_uiNorm`, `exists_implicit_sol_karcherMapHerm`, `exists_implicit_sol_karcherMapHerm_uiNorm`, `exists_unique_implicit_karcherMapHerm`, `exists_unique_implicit_karcherMapHerm_uiNorm`, and `contDiffOn_karcherMeanHerm` (`KarcherRegularity.lean`) prove Lemma 3, Lemma 4, Theorem 2 (in both operator norm and any definite unitarily invariant norm), and global $C^\infty$/real-analytic regularity of the Karcher mean directly on $S_{\mathrm{PD}}$ via the partial Fréchet derivative of $F_{\bm{w}}$ without assuming square-root representability.

### 4. Threshold exponent $\mathcal{C}^{-1}$ vs. $\mathcal{C}^{-r}$ for $r > 1$ (Sections 5–7, Theorems 3–6 and Corollary 1)

- **Discrepancy**: The Markov tail bounds in Sections 5–7 (Theorems 3–6 and Corollary 1) state $\mathrm{Pr}(\mathcal{U} \npreceq \mathcal{C}) \le \mathrm{Tr}(\mathbb{E}[\mathcal{V}^r] \star_N \mathcal{C}^{-1})$ for $r \ge 1$. When $r > 1$, scaling $\mathcal{U}, \mathcal{V}, \mathcal{C}$ shows that homogeneity requires $\mathcal{C}^{-r}$ rather than $\mathcal{C}^{-1}$ (the two agree at $r = 1$).
- **Counterexample**: `not_probReal_not_le_le_trace_mul_inv_fin_two` (`Papers/arxiv_2308_06478/TensorPreliminaries.lean`), taking $\mathcal{V} = \frac{1}{4} I_2$, $\mathcal{C} = \frac{1}{5} I_2$, $r = 2$, where $\mathrm{Pr}(\mathcal{V} \npreceq \mathcal{C}) = 1 > \frac{5}{8} = \mathrm{Tr}(\mathbb{E}[\mathcal{V}^2]\mathcal{C}^{-1})$.
- **Repaired statements**: `probReal_not_le_le_re_trace_integral_rpow_mul_rpow_neg` (`TensorPreliminaries.lean`) and all probabilistic tail bounds in `PowerKarcherTailBounds.lean` and `DeformedMeanBounds.lean` establish the bound with $\mathcal{C}^{-r}$ for all $r \ge 1$.

### 5. Extra factor in the third displayed inequality of Theorem 4 (Section 6)

- **Discrepancy**: The third displayed inequality of Theorem 4 writes $\mathrm{Tr}(\mathbb{E}[(\mathfrak{P}_{\bm{w}, q}(\mathcal{X}_1^p, \dots, \mathcal{X}_k^p) \mathfrak{P}_{\bm{w}, q}(\mathcal{X}_1, \dots, \mathcal{X}_k))^r] \star_N \mathcal{C}^{-1})$ with a stray factor $\mathfrak{P}_{\bm{w}, q}(\mathcal{X}_1, \dots, \mathcal{X}_k)$ absent from the corresponding deterministic inequality in the proof of Theorem 4. The printed inequality fails even at $r = 1$.
- **Counterexample**: `not_probReal_weightedPowerMean_mul_lower_stray_factor_fin_two` (`Papers/arxiv_2308_06478/PowerKarcherTailBounds.lean`), taking $k = 1$, $p = \frac{1}{2}$, $q = 1$, $r = 1$, $\mathcal{X}_1 = \frac{1}{4} I_2$, $\mathcal{C} = \frac{2}{5} I_2$, giving $\mathrm{LHS} = 1 > \frac{5}{8} = \mathrm{RHS}$.
- **Repaired statement**: `probReal_weightedPowerMean_mul_lower` (`PowerKarcherTailBounds.lean`), omitting the extra factor and using $\mathcal{C}^{-r}$.

### 6. Contraction vs. expansion hypothesis in Lemma 10 (Section 7)

- **Discrepancy**: Lemma 10 assumes $\mathcal{B}^2 \preceq \mathcal{I}$ and concludes $\mathcal{B} \star_N \mathcal{A}^p \star_N \mathcal{B} \preceq K(M, m, p)(\mathcal{B} \star_N \mathcal{A} \star_N \mathcal{B})^p$ for $p > 1$. Because the left-hand side scales quadratically in $\mathcal{B}$ while the right-hand side scales as degree $2p > 2$, the unscaled inequality fails for contractions and requires the expansion hypothesis $\mathcal{I} \preceq \mathcal{B}^2$ (so that the negative secant intercept $b < 0$ satisfies $b \mathcal{B}^2 \preceq b \mathcal{I}$).
- **Counterexample**: `not_conj_rpow_le_kantorovichConst_of_sq_le_one_fin_two` (`Papers/arxiv_2308_06478/KantorovichInequalities.lean`).
- **Repaired statements**: `conj_rpow_le_kantorovichConst_smul_rpow_of_one_le_sq` (under $\mathcal{I} \preceq \mathcal{B}^2$) and `conj_rpow_le_inv_rpow_kantorovichConst_smul_rpow_of_sq_ge` (under general $\beta \mathcal{I} \preceq \mathcal{B}^2$, $\beta > 0$, with factor $\beta^{-(p-1)}$) in `KantorovichInequalities.lean`.

### 7. Swapped extremal eigenvalues in Theorem 5 (Section 7)

- **Discrepancy**: Applying the contraction form of Lemma 10 to $\lambda_{\min}^{1/2}(\mathcal{X})\mathcal{X}^{-1/2}$ led the first displayed inequality of Theorem 5 and the corresponding deterministic inequality in its proof ($q \in (0, 1]$) to pair $K_1 K_2^{1/q}$ with $\lambda_{\min}^{p-1}(\mathcal{X})$ instead of $\lambda_{\max}^{p-1}(\mathcal{X})$, and led the second displayed inequality of Theorem 5 ($q \in [-1, 0)$) to pair $K_1^{-1}(K'_2)^{1/q}$ with $\lambda_{\max}^{p-1}(\mathcal{X})$ instead of $\lambda_{\min}^{p-1}(\mathcal{X})$. Both the deterministic and probabilistic inequalities fail even at $r = 1$.
- **Counterexamples**: `not_weightedPowerMean_rpow_le_kantorovich_eigMin_fin_two` (refuting the $q \in (0, 1]$ deterministic and probabilistic inequalities of Theorem 5 at $q = 1, p = 2, r = 1, m = 1, M = 2$, $\mathcal{A}_1 = \mathrm{diag}(1, 2)$) and `not_kantorovich_inv_eigMax_le_weightedPowerMean_neg_rpow_fin_two` (refuting the $q \in [-1, 0)$ inequality of Theorem 5 at $q = -1, p = 2, r = 1, m = 1, M = 2$, $\mathcal{A}_1 = \mathrm{diag}(1, 2)$) in `Papers/arxiv_2308_06478/PowerKarcherTailBounds.lean`.
- **Repaired statements**: `weightedPowerMean_rpow_le_kantorovich_eigMax`, `kantorovich_inv_eigMin_le_weightedPowerMean_neg_rpow`, `probReal_weightedPowerMean_rpow_not_le_le_kantorovich`, and `probReal_kantorovich_inv_weightedPowerMean_neg_not_le_le` (`PowerKarcherTailBounds.lean`), using $\lambda_{\max}^{p-1}$ for $q \in (0, 1]$, $\lambda_{\min}^{p-1}$ for $q \in [-1, 0)$, and $\mathcal{C}^{-r}$ for $r \ge 1$ across the full Theorem 5 domain $p \ge 1$ and $0 < m \le M$.

### 8. Swapped extremal eigenvalues in Theorem 6 (Section 7)

- **Discrepancy**: For the same reason as Theorem 5, the deterministic inequality in the proof of Theorem 6 and the two displayed probabilistic inequalities of Theorem 6 pair $K(M, m, p)$ with $\lambda_{\min}^{p-1}(\mathcal{X})$ above and $K(M, m, p)^{-1}$ with $\lambda_{\max}^{p-1}(\mathcal{X})$ below, which fails even at $r = 1$.
- **Counterexample**: `not_deformedMean_rpowInv_le_kantorovichConst_eigMin_fin_two` (`Papers/arxiv_2308_06478/DeformedMeanBounds.lean`).
- **Repaired statements**: `deformedMean_rpowInv_le_kantorovichConst_eigMax_smul`, `kantorovichConst_inv_eigMin_smul_le_deformedMean_rpowInv`, `deformedMean_rpowInv_kantorovichConst_bounds`, `deformedMean_rpowInv_kantorovichConst_div_bounds`, `probReal_deformedMean_rpowInv_not_le_le`, and `probReal_kantorovichConst_inv_deformedMean_not_le_le` (`DeformedMeanBounds.lean`), pairing $K(M, m, p)$ with $\lambda_{\max}^{p-1}(\mathcal{X})$ above and $K(M, m, p)^{-1}$ with $\lambda_{\min}^{p-1}(\mathcal{X})$ below across the full Theorem 6 domain $p \ge 1$, $r \ge 1$, and $0 < m \le M$ (with $\mathcal{C}^{-r}$).

### Domain Extensions and Abstract Scope

- **Bivariate Kubo–Ando PSD transformer inequality (`Papers/arxiv_2308_06478/BivariateMeans.lean`)**: Because `kuboAndoMean` is defined via `X⁻¹` and `CFC.sqrt X⁻¹` on positive definite inputs, Axiom (ii) (the transformer inequality) for arbitrary positive semidefinite $\mathcal{Z}$ (including singular $\mathcal{Z}$) is formalized via the canonical monotone continuity extension (Axiom (iii)) `kuboAndoMeanPSD g X Y := Filter.limUnder (𝓝[>] 0) (fun ε ↦ kuboAndoMean g (X + ε • 1) (Y + ε • 1))`. `mul_kuboAndoMeanPSD_mul_le` and `mul_kuboAndoMean_mul_le` prove $\mathcal{Z} \star_N (\mathcal{X} \sigma_g \mathcal{Y}) \star_N \mathcal{Z} \preceq (\mathcal{Z} \star_N \mathcal{X} \star_N \mathcal{Z}) \sigma_g (\mathcal{Z} \star_N \mathcal{Y} \star_N \mathcal{Z})$ for every positive semidefinite `Z`, while `exists_strict_mul_kuboAndoMean_mul_lt_fin_two` confirms strict inequality for a rank-one singular `Z`.
- **Banach-space abstract prederivative framework (`Papers/arxiv_2308_06478/PrederivativeImplicit.lean`)**: Lemma 5, Lemma 4, and Theorem 2 of Section 4 are formalized in arbitrary real Banach spaces `E` (`[CompleteSpace E]`) and arbitrary real normed spaces `F` (without assuming finite dimensionality of `F`) via continuous finite-rank approximation and an iterative right-inverse construction on compact sets.
- **Continuous boundary extension of $K(M, m, p)$ (`Papers/arxiv_2308_06478/KantorovichInequalities.lean`)**: While Eq. (134) writes the raw Kantorovich ratio formula (which has a $0 / 0$ indeterminacy at $p = 1$ and $m = M$) and notes $K(M, m, p) > 1$ (valid on $0 < m < M$, $p > 1$), Theorems 5 and 6 assume $p \ge 1$ and $m \mathcal{I} \preceq \mathcal{A}_i \preceq M \mathcal{I}$ (allowing $m = M$). `kantorovichConst` takes the continuous limit `1` on `p = 1 ∨ M = m` (`kantorovichConst_one_right`, `kantorovichConst_self`), allowing `KantorovichInequalities.lean`, `PowerKarcherTailBounds.lean`, and `DeformedMeanBounds.lean` to cover all $p \ge 1$ and $0 < m \le M$.

### Minor Typographical Notes

In addition to the statement discrepancies above, the formalization silently corrects three clear typographical slips in `AHType_MultiArgu_v4.tex`:
- Eq. (8) (Section 3.1) transposes the outer/inner exponents $\pm 1/2$ relative to $\mathcal{X}^{1/2} g(\mathcal{X}^{-1/2} \mathcal{Y} \mathcal{X}^{-1/2}) \mathcal{X}^{1/2}$ (used consistently in Eq. (16) in the proof of Lemma 2).
- Eq. (9) (Section 3.1, congruence invariance axiom) writes $\mathcal{H}$ for $\mathcal{A}$ on the right-hand side of $\mathcal{A}^{\mathrm{H}} \star_N \mathcal{X}_i \star_N \mathcal{A}$.
- The definition of the generalized Kantorovich constant in Section 7 (Eq. 132) writes $F(M)$ for $f(M)$ in the denominator $p(mf(M) - Mf(m))$.
