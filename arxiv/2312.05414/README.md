# Fisher Zeros and Critical Behavior for the Ising Model on Sierpinski Gasket

Lean 4 formalization of Shaosong Liu, *Fisher Zeros and its Critical Behavior for the Ising Model on Sierpinski Gasket* (`arXiv:2312.05414v1`), isolated inside `namespace Papers.arxiv_2312_05414`.

## Formalization Notes

During the formalization of Shaosong Liu, *Fisher Zeros and its Critical Behavior for the Ising Model on Sierpinski Gasket* (`Fisher_zeros_and_critical_behavior_for_the_Ising_model_on_Sierpinski_gasket.tex`, `arXiv:2312.05414v1`), three minor statement discrepancies in the source text were identified, formally refuted under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), and paired with sharp amended statements.

1. **Theorem 1.1 (`Fisher_zeros_and_critical_behavior_for_the_Ising_model_on_Sierpinski_gasket.tex:72`, `arXiv:2312.05414v1`; display typo at line 1277)**
   - **Note**: Theorem 1.1 states that for $y \in \mathbb{R}^+ := [0, \infty)$, the thermodynamic pressure function $p(y) = \frac{1}{4} m(y^4) - \frac{1}{4} \log y$ is analytic. Because $m$ is analytic at $0 \in [0, \infty)$ whereas $-\frac{1}{4} \log y \to +\infty$ as $y \to 0^+$, $p(y)$ diverges to $+\infty$ as $y \to 0^+$ and cannot be continuous or real-analytic on $[0, \infty)$ at $y = 0$ regardless of the value assigned at $y = 0$. In addition, line `1277` in the proof of Theorem 1.1 writes $m(y)$ in place of $\frac{1}{4} m(y^4)$.
   - **Formal disproof (standard Lean axioms)**: `Papers.arxiv_2312_05414.tendsto_pressureFun_nhdsWithin_zero_atTop`, `Papers.arxiv_2312_05414.not_continuousWithinAt_pressureFun_Ici_zero`, `Papers.arxiv_2312_05414.not_analyticOn_pressureFun_Ici_zero`, and `Papers.arxiv_2312_05414.not_analyticOn_update_pressureFun_Ici_zero` (in `Papers/arxiv_2312_05414/PressureAsymptotics.lean`).
   - **Formalization**: `Papers.arxiv_2312_05414.analyticOn_pressureFun` proves real-analyticity of $p$ on the open positive half-line $(0, \infty)$ (matching physical temperatures $T > 0$ and $y = e^{J/T} > 1$, alongside `Papers.arxiv_2312_05414.analyticOn_potentialM` on $[0, \infty)$).

2. **Lemma 6.7 (Section 6.2, `Fisher_zeros_and_critical_behavior_for_the_Ising_model_on_Sierpinski_gasket.tex:1003`, `arXiv:2312.05414v1`)**
   - **Note**: Lemma 6.7 writes that $\mathrm{supp}(\mu_\infty) \cap \{x \in \mathbb{C} \mid 11 < \Re(x) < \Re(f(L_{11}))\}$ is bounded, using $f(L_{11})$ instead of the inverse branch $h(L_{11})$ (or $h(11)$). On the vertical line $L_{11} = \{\Re(x) = 11\}$, the renormalization map $f(x) = (x^2 - x + 4)/(x + 3)$ satisfies $\Re(f(x)) \le 57/7 < 11$ (with $f(11) = 57/7$), so $\{x \in \mathbb{C} \mid 11 < \Re(x) < \Re(f(y))\}$ is empty for every $y \in L_{11}$.
   - **Formal disproof (standard Lean axioms)**: `Papers.arxiv_2312_05414.re_ratF_le_of_mem_vertLine_eleven`, `Papers.arxiv_2312_05414.ratF_eleven`, and `Papers.arxiv_2312_05414.empty_inter_strip_ratF_eleven` (in `Papers/arxiv_2312_05414/JuliaSetSupport.lean`).
   - **Formalization**: `Papers.arxiv_2312_05414.bounded_support_inter_strip_eleven_invBranchH` proves $14 < \Re(h(11)) < 16$ and boundedness of $(\mathrm{supp}(\mu_\infty^+) \cap \mathbb{C}) \cap \{x \in \mathbb{C} \mid 11 < \Re(x) < \Re(h(11))\}$ (together with `Papers.arxiv_2312_05414.bounded_support_inter_strip_eleven_sixteen` on $\{11 < \Re(x) < 16\}$).

3. **Definition 6.9 and Lemma 6.10 (Section 6.2, `Fisher_zeros_and_critical_behavior_for_the_Ising_model_on_Sierpinski_gasket.tex:1011–1017`, `arXiv:2312.05414v1`)**
   - **Note**: Definition 6.9 defines $\mathfrak{P}_n := \mathrm{supp}(\mu_\infty) \cap \{x \in \mathbb{C} \mid \Re(x) > f^{\circ (n-1)}(L_{11})\}$ (intended $\Re(h^{\circ (n-1)}(11))$ or $11 + 3(n-1)$) and Lemma 6.10 states $\mathfrak{P}_{N_1} \subset \mathbb{H}_0$, using forward iterates of $f$ rather than $h$. While $n = 1$ gives $f^{\circ 0}(L_{11}) = L_{11}$ and $\{\Re(x) > 11\} \subset \mathbb{H}_0$, because $\Re(f^{\circ n}(11)) \in [1, 57/7]$ for all $n \ge 1$ and $\Re(f^{\circ n}(11)) < 2$ for all $n \ge 4$, the half-plane $\{x \in \mathbb{C} \mid \Re(x) > \Re(f^{\circ (n-1)}(11))\}$ fails to lie in $\mathbb{H}_0 = \{\Re(x) > 10\}$ for every $n \ge 2$, and its intersection with $\mathrm{supp}(\mu_\infty^+)$ contains points $z_2 \in f^{-2}(-1)$ with $2 < \Re(z_2) \le 10$ for every $n \ge 5$.
   - **Formal disproof (standard Lean axioms)**: `Papers.arxiv_2312_05414.re_iterate_ratF_eleven_lt_ten`, `Papers.arxiv_2312_05414.re_iterate_ratF_eleven_lt_two`, `Papers.arxiv_2312_05414.not_re_gt_iterate_ratF_eleven_subset_rightHalfPlaneTen`, and `Papers.arxiv_2312_05414.not_support_inter_re_gt_iterate_ratF_eleven_subset_rightHalfPlaneTen` (in `Papers/arxiv_2312_05414/JuliaSetSupport.lean`).
   - **Formalization**: `Papers.arxiv_2312_05414.rightShiftDomain`, `Papers.arxiv_2312_05414.rightShiftDomain_subset_rightHalfPlaneTen`, and `Papers.arxiv_2312_05414.iterate_invBranchH_mapsTo_rightShiftDomain` verify that $h^{\circ (n-1)}(\{\Re(x) > 11\}) \subseteq \{x \in \mathbb{C} \mid \Re(x) > 11 + 3(n-1)\} \subseteq \mathbb{H}_0$ for every $n \ge 1$.

## Source & Attribution

- **Title**: *Fisher zeros and critical behavior for the Ising model on Sierpinski gasket*
- **Author(s)**: Shaosong Liu
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: <https://arxiv.org/abs/2312.05414> (`arXiv:2312.05414v1`, `math.DS`, 2023-12-08)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (<https://creativecommons.org/publicdomain/zero/1.0/>; legal code: <https://creativecommons.org/publicdomain/zero/1.0/legalcode>)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see <https://creativecommons.org/publicdomain/zero/1.0/legalcode>).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, propositions, lemmas, corollaries, and theorems across Sections 1–7 of `arXiv:2312.05414v1` are formalized inside `namespace Papers.arxiv_2312_05414`.

Three statement discrepancies in `arXiv:2312.05414v1` (Theorem 1.1 at $y = 0$, Lemma 6.7 at line 1003, and Definition 6.9 / Lemma 6.10 at lines 1011–1017) are formally refuted and paired with sharp amended theorems; see `## Formalization Notes`.

## Module Structure

| Module | Sections | Content |
|:--- |:--- |:--- |
| `Papers/arxiv_2312_05414/GasketIsing.lean` | 1.2, 1.3, 2 | Sierpinski gasket graphs $\mathcal{G}_n$, Ising spin configurations, Hamiltonian, partition function $Z_n(y)$, partial partition functions $U_n(y), V_n(y)$, recurrence relations, and base cases $Z_0, Z_1, Z_2$. |
| `Papers/arxiv_2312_05414/HarmonicEstimates.lean` | 5 | Renormalization map $f(x) = \frac{x^2 - x + 4}{x + 3}$, right half-planes $\mathbb{H}_0, \mathbb{H}^+$, slit-plane square root (Lemma 5.2), discriminant $\mathfrak{a}(x)$ (Lemma 5.3), and five harmonic series estimates (Lemma 5.4). |
| `Papers/arxiv_2312_05414/InverseBranchDynamics.lean` | 5 | Principal square-root inverse branch $h$ on $\mathbb{C} \setminus [-15, 1]$, uniqueness (Lemma 5.5), forward invariance of $\mathbb{H}_0 = \{\Re(x) > 10\}$, and asymptotic behavior of $h^{\circ n}(x)$ (Theorem 5.1). |
| `Papers/arxiv_2312_05414/PolynomialFactorization.lean` | 1.4, 3 | Integer polynomials $\tilde{U}_n, \tilde{V}_n, M_n, T_n \in \mathbb{Z}[X]$, recurrence for $M_n$ (Theorem 1.2), definition and factorization of $T_n$ (Definition 3.1, Theorem 3.2), Möbius conjugacy $\phi(x) = \frac{4}{x - 1}$ between $f$ and $g(z) = z^2 + z$ (Theorem 3.3), divisibility of coefficients of $M_n(2X + 1)$, and rational-function degree $\deg Z_n = 4 \cdot 3^n$ (Corollary 1.3). |
| `Papers/arxiv_2312_05414/FatouCoord.lean` | 6.1 | Fatou coordinate $F(x) = \lim_{n \to \infty} (h^{\circ n}(x) - 4n + 4 \log(x + 4n))$ on $\{\Re(x) > 10\}$, uniform convergence, holomorphy, Abel functional equation $F(h(x)) = F(x) + 4$, and univalence (Proposition 6.2, Lemma 6.3). |
| `Papers/arxiv_2312_05414/MeasureConvergence.lean` | 4 | Root simplicity and disjointness for $T_n$ (Lemma 4.2), canonical polynomial/rational-function Laplacian signed measures $\mu_n = \frac{1}{3^n}\Delta \log |M_n|$ and $\zeta_n = \frac{1}{4\cdot 3^n}\Delta \log |Z_n|$ on the Riemann sphere `OnePoint ℂ`, exact preimage-fiber decompositions, and exponential total variation convergence to $\mu_\infty, \zeta_\infty$ (Theorem 1.4, Corollary 4.1). |
| `Papers/arxiv_2312_05414/UniversalDistance.lean` | 1.5, 6.2 | Backward orbit tree $\mathfrak{P}$ of $-1$ and $-3$ under $f$, escape of $\{\Re(x) < -3\}$ into the Fatou set (Lemma 6.4), root coincidence `allZerosSet_eq_iUnion_roots_polyM`, universal positive distance from $[0, \infty)$ to the closure of all Fisher zeros (Theorem 1.5, Theorem 6.1(1)), and strip exclusion near $[0, \infty)$ (Theorem 6.1(2)). |
| `Papers/arxiv_2312_05414/JuliaSetSupport.lean` | 6.2 | Characterization $\overline{\mathfrak{P}} = J(f) \cup \mathfrak{P}$ (Lemma 6.5) and measure support $\mathrm{supp}(\mu_\infty^+)$ via Brolin's theorem (Theorem 6.6, Theorem 6.1), vertical lines $L_a$, Fatou shift $l$ (Lemma 6.8), and formalization repairs for Lemma 6.7 and Definition 6.9 / Lemma 6.10. |
| `Papers/arxiv_2312_05414/PressureAsymptotics.lean` | 1.1, 7 | Logarithmic potentials $m_n, m$, thermodynamic pressure $p(y) = \frac{1}{4} m(y^4) - \frac{1}{4} \log y$, convergence $m_n \to m$ and $p_n \to p$, integral formulas eqs. (7.2) and (1.6), real-analyticity of $m$ on $[0, \infty)$ and $p$ on $(0, \infty)$ (with formal disproof at $y = 0$), $\lim_{x \to \infty}(m(x) - \log x) = 0$, and $\lim_{y \to \infty} \lvert p(y) - \frac{3}{4} \log y \rvert = 0$ (Theorem 1.1). |

## Source-to-Lean Theorem Correspondence

| Paper Reference | Lean Declaration(s) |
|:--- |:--- |
| Section 1.1 / Theorem 1.1 | `analyticOn_pressureFun`, `tendsto_pressureFun_sub_three_quarters_log`, `tendsto_pressureFun_nhdsWithin_zero_atTop`, `not_continuousWithinAt_pressureFun_Ici_zero`, `not_analyticOn_pressureFun_Ici_zero`, `not_analyticOn_update_pressureFun_Ici_zero` |
| Section 1.2–1.3 / eq. (1.1) | `GasketVertex`, `gasketGraph`, `SpinConfig`, `isingHamiltonian`, `gibbsWeight`, `partitionFun`, `finitePressure`, `tendsto_finitePressure`, `pressureFun_eq_setIntegral_zetaLimitMeasure` |
| Section 1.4 / Theorem 1.2 | `polyM`, `y_pow_mul_partitionFun_eq`, `partitionFun_eq_two_mul_polyM_div`, `polyM_recurrence` |
| Section 1.4 / Corollary 1.3 | `polyM_monic`, `natDegree_polyM`, `two_pow_dvd_polyM_comp_two_X_add_one`, `ratPartitionFun`, `natDegree_ratPartitionFun`, `evalP1_ratPartitionFun_finite` |
| Section 1.5 / Theorem 1.4 | `ratFuncLaplacianMeasure`, `zetaMeasure`, `zetaMeasure_eq_fiber_sum`, `zetaLimitMeasure`, `zetaMeasure_sub_zetaLimitMeasure_totalVariation`, `tendsto_zetaMeasure_totalVariation` |
| Section 1.5 / Theorem 1.5 | `allZerosSet`, `allZerosSet_eq_iUnion_roots_polyM`, `exists_pos_dist_closure_iUnion_roots_polyM_nonnegReal`, `exists_pos_dist_closure_allZerosSet_nonnegReal` |
| Section 2 (eqs. (2.1)–(2.6)) | `partialPartitionU`, `partialPartitionV`, `partitionFun_eq_two_mul_add_six_mul`, `partialPartitionU_succ`, `partialPartitionV_succ`, `partitionFun_zero`, `partitionFun_one`, `partitionFun_two` |
| Section 3 / Definition 3.1 | `polyG`, `evalG`, `polyT` |
| Section 3 / Theorem 3.2 | `polyT_factorization`, `aeval_polyT_eq_prod` |
| Section 3 / Theorem 3.3 | `mobiusPhi`, `evalG_mobiusPhi`, `polyT_monic`, `natDegree_polyT`, `aeval_polyM_eq_polyT_comp_mobiusPhi` |
| Section 4 / Lemma 4.2 | `simple_roots_evalG_iterate_add_one`, `simple_roots_evalG_iterate_add_two`, `disjoint_roots_evalG_iterate` |
| Section 4 / Corollary 4.1 | `polyLaplacianMeasure`, `muMeasure`, `muMeasure_eq_fiber_sum`, `muLimitMeasure`, `muMeasure_sub_muLimitMeasure_totalVariation`, `tendsto_muMeasure_totalVariation` |
| Section 5 / Lemma 5.2–5.4 | `principalSqrt`, `differentiableOn_principalSqrt`, `principalSqrt_sq`, `quadDiscrA`, `quadDiscrA_mem_slitPlane`, `quadDiscrA_re_pos`, `norm_quadDiscrA_gt`, `norm_sum_inv_sub_log_lt`, `norm_sum_inv_lt`, `sum_inv_cube_lt`, `sum_inv_sq_lt`, `sum_log_div_sq_lt` |
| Section 5 / Lemma 5.5 | `invBranchH`, `differentiableOn_invBranchH`, `ratF_invBranchH`, `tendsto_invBranchH_sub_add_four`, `eq_invBranchH_of_right_inv` |
| Section 5 / Theorem 5.1 | `iterate_invBranchH_mem_rightHalfPlaneTen`, `re_iterate_invBranchH_gt`, `exists_const_iterate_invBranchH_bound`, `tendsto_im_log_iterate_invBranchH` |
| Section 6.1 / Lemma 6.3 | `injOn_of_asymptotic_log` |
| Section 6.1 / Proposition 6.2 | `fatouApprox`, `fatouCoordF`, `tendstoUniformlyOn_fatouApprox`, `differentiableOn_fatouCoordF`, `fatouCoordF_invBranchH`, `norm_fatouCoordF_sub_bound`, `injOn_fatouCoordF`, `fatouCoordF_im_eq_zero` |
| Section 6.2 / Theorem 6.1 | `juliaSetRatF`, `support_muLimitPosMeasure_eq`, `support_totalVariation_muLimitMeasure_eq`, `coe_preimage_support_muLimitPosMeasure_eq_allZeros`, `exists_pos_dist_support_muLimitPosMeasure_nonnegReal`, `exists_strip_support_muLimitPosMeasure`, `exists_pos_dist_closure_preimageSetP_nonnegReal`, `exists_strip_closure_preimageSetP` |
| Section 6.2 / Lemma 6.4–6.5, Theorem 6.6 | `leftHalfPlaneNegThree_subset_fatouSet`, `closure_preimageSetP_diff_subset_juliaSetRatF`, `closure_preimageSetP_eq_union`, `coe_preimage_support_muLimitPosMeasure`, `polePreimageAt_subset_juliaSetRatF`, `juliaSet_evalG_subset_closure_preimage_neg_two` |
| Section 6.2 / Lemma 6.7 | `re_ratF_le_of_mem_vertLine_eleven`, `ratF_eleven`, `empty_inter_strip_ratF_eleven`, `bounded_support_inter_strip_eleven_invBranchH`, `bounded_support_inter_strip_eleven_sixteen` |
| Section 6.2 / Lemma 6.8 | `vertLine`, `fatouShift`, `fatouShift_comp_fatouCoordF`, `image_fatouShift_vertLine` |
| Section 6.2 / Definition 6.9, Lemma 6.10 | `re_iterate_ratF_eleven_lt_ten`, `re_iterate_ratF_eleven_lt_two`, `not_re_gt_iterate_ratF_eleven_subset_rightHalfPlaneTen`, `not_support_inter_re_gt_iterate_ratF_eleven_subset_rightHalfPlaneTen`, `rightShiftDomain`, `rightShiftDomain_subset_rightHalfPlaneTen`, `iterate_invBranchH_mapsTo_rightShiftDomain` |
| Section 7 (eqs. (7.1)–(7.14)) | `finitePotentialM`, `potentialM`, `pressureFun`, `tendsto_finitePotentialM`, `potentialM_eq_setIntegral_muLimitMeasure`, `analyticOn_potentialM`, `tendsto_potentialM_sub_log` |
