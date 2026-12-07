# On the Eigenvalues and Energy of the $A_\alpha$-Matrix of Graphs

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the preprint *On the eigenvalues and energy of the $A_\alpha$-matrix of graphs* by Nijara Konch, A. Bharali, and S. Pirzada (`arXiv:2304.00554v1`, `main.tex`).

## Formalization Notes

All items below refer to compiled text in `main.tex` (`arXiv:2304.00554v1`). Each discrepancy has a compiling counterexample on genuine graphs or matrices in [`Counterexamples.lean`](Papers/arxiv_2304_00554/Counterexamples.lean) (Sections 2–3) or [`EnergyCounterexamples.lean`](Papers/arxiv_2304_00554/EnergyCounterexamples.lean) (Section 4) and an amended statement in the corresponding Lean 4 module under standard Lean axioms.

### 1. Section 2 — Preliminaries

1. **Symmetry omitted in Lemma 2.5 (`main.tex:88–93`)**
   - **Compiled statement**: States that for any non-negative $n \times n$ matrix $B$ ($n \ge 3$) with $a = \mathrm{tr}(B)$ and $b = \mathrm{tr}(B^2)$, $\rho(B) \le \frac{a}{n} + \sqrt{\frac{n-1}{n}(b - \frac{a^2}{n})}$.
   - **Note**: Without symmetry, $\mathrm{tr}(B^2)$ need not equal $\sum_i \lambda_i(B)^2$. For the $3 \times 3$ cyclic permutation matrix $B$ (`B i j = 1` iff `(i + 1) % 3 = j`), $B$ has eigenvalue $1$ with eigenvector $(1, 1, 1)^T$ (unique real root of its characteristic polynomial $x^3 - 1$), whereas $\mathrm{tr}(B) = \mathrm{tr}(B^2) = 0$, giving right-hand side $0 < 1$.
   - **Counterexample and formalization**: [`counterexample_lemma_5_nonsymm`](Papers/arxiv_2304_00554/Counterexamples.lean#L203) disproves the non-symmetric version; [`lemma_5_symm_maxEigenvalue_le`](Papers/arxiv_2304_00554/SpectralPrelims.lean#L551), [`lemma_5_symm_abs_eigenvalue_sub_trace_div_le`](Papers/arxiv_2304_00554/SpectralPrelims.lean#L491), and [`lemma_5_symm_maxEigenvalue_eq_iff`](Papers/arxiv_2304_00554/SpectralPrelims.lean#L563) formalize the symmetric theorem and its equality condition (`B.IsSymm`, which covers all $A_\alpha(G)$ matrices used in Section 4).

2. **Necessity of regularity in Milovanović's Zagreb equality, Theorem 2.11 (`main.tex:109–115`)**
   - **Compiled statement**: Claims equality in $M_1(G) \ge \frac{4m^2}{n} + \frac{(\Delta - \delta)^2}{2}$ holds for connected $G$ if and only if $G$ is regular.
   - **Note**: Regularity is sufficient, not necessary. The connected non-regular paw graph (`pawGraph` on $4$ vertices, degree sequence $(3, 2, 2, 1)$) has $M_1 = 18 = 4 \cdot 4^2 / 4 + (3 - 1)^2 / 2$.
   - **Counterexample and formalization**: [`counterexample_theorem_2_milovanovic_eq_paw`](Papers/arxiv_2304_00554/Counterexamples.lean#L256); exact equality characterization proved in [`theorem_2_milovanovic_eq_iff`](Papers/arxiv_2304_00554/ZagrebBounds.lean#L477) ($G$ is regular, or there exist $u \ne v$ with degrees $\Delta, \delta$ and every other vertex has degree $\bar{d} = (\Delta + \delta)/2$).

3. **Necessity of regularity in Fath–Tabar's Zagreb equality, Lemma 2.12 (`main.tex:116–122`)**
   - **Compiled statement**: Claims equality in $M_1(G) \le \frac{4m^2}{n} + \frac{n}{4}(\Delta - \delta)^2$ holds for connected $G$ if and only if $G$ is regular.
   - **Note**: Regularity is sufficient, not necessary. On the connected non-regular path $P_4$ (degree sequence $(2, 2, 1, 1)$), $M_1(P_4) = 10 = 4 \cdot 3^2 / 4 + \frac{4}{4}(2 - 1)^2$.
   - **Counterexample and formalization**: [`counterexample_lemma_8_fath_tabar_eq_p4`](Papers/arxiv_2304_00554/Counterexamples.lean#L308); exact equality characterization proved in [`lemma_8_fath_tabar_eq_iff`](Papers/arxiv_2304_00554/ZagrebBounds.lean#L591) ($G$ is regular, or $n$ is even with $n/2$ vertices of degree $\Delta$ and $n/2$ of degree $\delta$).

4. **Range $\alpha \in [0, 1)$ omitted in Proposition 2.7 (`main.tex:97–99`)**
   - **Compiled statement**: States "For any connected graph, the multiplicity of the largest $A_\alpha$-eigenvalue is 1."
   - **Note**: At $\alpha = 1$, $A_1(G) = D(G)$, so for any connected graph with multiple vertices of maximum degree the largest eigenvalue $\Delta$ has multiplicity $> 1$. On $K_2$, $A_1(K_2) = I_2$ has spectral radius $1$ with multiplicity $2 \ne 1$.
   - **Counterexample and formalization**: [`counterexample_proposition_1_alpha_one`](Papers/arxiv_2304_00554/Counterexamples.lean#L353); [`proposition_1_eigenvalueMultiplicity_maxEigenvalue`](Papers/arxiv_2304_00554/SpectralPrelims.lean#L674) adds `0 ≤ α` and `α < 1`.

### 2. Section 3 — Strongly Regular Graph $A_\alpha$-Spectrum (Theorem 3.1, `main.tex:131–169`)

1. **Missing exponent in the discriminant $d$ (`main.tex:140, 163`)**
   - **Compiled statement**: Writes $d = \{2r\alpha + (1-\alpha)(a-c)\} + 4\{(r-c)(1-\alpha)^2 - r\alpha(1-\alpha)(a-c) - r^2\alpha^2\}$ without squaring the first term (whereas the quadratic formula in `main.tex:161–163` requires $B^2 - 4C$).
   - **Counterexample and formalization**: On $C_5$ (`(5, 2, 0, 1)`-SRG) at $\alpha = 1/2$, the un-squared formula evaluates to $1/2$, whereas the true discriminant is $5/4$ (consistent with the $C_5$ example at `main.tex:170`). Proved in [`counterexample_srg_discriminant_typo`](Papers/arxiv_2304_00554/Counterexamples.lean#L384) and [`srgConvexAdjDiscriminant`](Papers/arxiv_2304_00554/Eigenvalues.lean#L70).

2. **Swapped $\pm$ signs in the multiplicity formulas (`main.tex:135–138, 167–168`)**
   - **Compiled statement**: Assigns $+\frac{\{2r\alpha + (1-\alpha)(a-c)\}(n-1) + 2(r - 2\alpha m)}{\sqrt{d}}$ to $\theta_1 = \frac{B + \sqrt{d}}{2}$ and $-\frac{\dots}{\sqrt{d}}$ to $\theta_2 = \frac{B - \sqrt{d}}{2}$.
   - **Note**: Since $\theta_1 - \theta_2 = \sqrt{d}$ and $\theta_1 + \theta_2 = B$, solving $m_1 + m_2 = n - 1$ and $m_1 \theta_1 + m_2 \theta_2 = 2\alpha m - r$ gives $\sqrt{d}(m_1 - m_2) = 2(2\alpha m - r) - B(n - 1)$, so $m_1$ carries the $-$ sign and $m_2$ carries the $+$ sign. (On $C_5$, the numerator $B(n-1) + 2(r - 2\alpha m)$ vanishes identically for all $\alpha$, masking the sign discrepancy.)
   - **Counterexample and formalization**: [`counterexample_srg_multiplicity_sign_swap`](Papers/arxiv_2304_00554/Counterexamples.lean#L402) on `cycleGraph 4` (`(4, 2, 0, 2)`-SRG) at $\alpha = 0$, where $\theta_1 = 0$ has multiplicity $2$ and $\theta_2 = -2$ has multiplicity $1$, while the paper's formulas give $1$ and $2$. Amended in [`srg_convexAdjSpectrum_eq`](Papers/arxiv_2304_00554/Eigenvalues.lean#L212).

3. **Omitted side conditions ($c > 0$, $r + 1 < n$, $\alpha < 1$) (`main.tex:131–141`)**
   - **Note**: The SRG definition (`main.tex:68`) permits $c = 0$, and the section permits $r + 1 = n$ and $\alpha = 1$. When $c = 0$ (e.g. $2K_2$, `(4, 1, 0, 0)`-SRG), $r = 1$ has multiplicity $2 \ne 1$; when $r + 1 = n$ (e.g. connected $K_3$ with `(3, 2, 1, 1)`-SRG parameters, `0 < c`, `α = 0`, `d = 4 > 0`), $\theta_1 = 1 \notin \mathrm{Spec}(A_0(K_3))$ has multiplicity $0$ while the formulas assign multiplicities $2$ and $0$ instead of $0$ and $2$; when $\alpha = 1$, $d = 0$ (division by zero in $m_1, m_2$) and $r$ has multiplicity $n$ (e.g. $5$ on $C_5$).
   - **Counterexample and formalization**: [`counterexample_srg_disconnected_two_k2`](Papers/arxiv_2304_00554/Counterexamples.lean#L456), [`counterexample_srg_complete_k3`](Papers/arxiv_2304_00554/Counterexamples.lean#L515), and [`counterexample_srg_alpha_one`](Papers/arxiv_2304_00554/Counterexamples.lean#L576); [`srg_convexAdjSpectrum_eq`](Papers/arxiv_2304_00554/Eigenvalues.lean#L212) includes `0 < c`, `r + 1 < n`, and `α < 1`.

### 3. Section 4 — Lower and Upper Bounds on $A_\alpha$-Energy

1. **Equality can hold in Theorem 4.1 for connected graphs (`main.tex:242–248, 276–277`)**
   - **Compiled statement**: Claims $E(A_\alpha(G)) > \sqrt{2y}$ for every connected graph with $n \ge 2$, $m \ge 1$, $\alpha \in [0, 1)$, stating "where equality can not be attained for connected graph."
   - **Note**: Equality in $\sum_{i < j} |\eta_i \eta_j| \ge |\sum_{i < j} \eta_i \eta_j|$ holds whenever all nonzero pairs $\eta_i \eta_j$ share the same sign, which happens when there is one positive deviation $+h$, one negative deviation $-h$, and $n - 2$ zero deviations at $\bar{p}$. This occurs for $K_2$ at every $\alpha \in [0, 1)$ and for $P_3$ at $\alpha = 0$ (spectrum $\{\sqrt{2}, 0, -\sqrt{2}\}$, $E = 2\sqrt{2} = \sqrt{8}$).
   - **Counterexample and formalization**: [`counterexample_thm_2_1_strictness`](Papers/arxiv_2304_00554/EnergyCounterexamples.lean#L239); non-strict bound and exact spectral iff characterization proved in [`thm_2_1_convexAdjEnergy_ge_sqrt_two_var`](Papers/arxiv_2304_00554/EnergyLowerBounds.lean#L473) and [`thm_2_1_convexAdjEnergy_eq_sqrt_two_var_iff`](Papers/arxiv_2304_00554/EnergyLowerBounds.lean#L488).

2. **Theorem 4.2 equality characterization (`main.tex:280–336`)**
   - **Disconnected two-eigenvalue graphs omitted (`main.tex:285–289`)**: Equality holds for $2C_3$ at $\alpha = 0$ ($E = 8$, spectrum $\{[2]^2, [-1]^4\}$, disconnected $2$-regular) and for $K_2 \sqcup K_1$ at $\alpha = 1/2$ ($E = 4/3$, spectrum $\{1, [0]^2\}$, non-regular with $2$ distinct eigenvalues), neither of which is $K_{n/2 \times 2}$, $K_{2m/n+1}$, or has $4$ eigenvalues as in `(i)` or `(ii)`. Formalized in [`counterexample_thm_3_disconnected_two_c3`](Papers/arxiv_2304_00554/EnergyCounterexamples.lean#L296) and repaired in [`thm_3_convexAdjEnergy_eq_spectrum_general`](Papers/arxiv_2304_00554/EnergyLowerBounds.lean#L816).
   - **Condition `(ii)` not sufficient (`main.tex:285, 288`)**: Having four distinct eigenvalues $\bar{p} \pm h, \bar{p} \pm k$ with $h > \frac{2m}{n}(1-\alpha)$ and $h > k$ does not force equality without the AM–GM condition $y = n s_0 s_{n-1}$ and balanced multiplicities. On connected $P_4$ at $\alpha = 0$, the spectrum is $\{\pm \varphi, \pm \varphi^{-1}\}$ with $h = \varphi > 3/2 = 2m/n$, yet $y = 6 \ne 4 = n s_0 s_3$, so the inequality is strict. Formalized in [`counterexample_thm_3_connected_p4`](Papers/arxiv_2304_00554/EnergyCounterexamples.lean#L410) and repaired for connected graphs in [`thm_3_convexAdjEnergy_eq_iff_connected`](Papers/arxiv_2304_00554/EnergyLowerBounds.lean#L1141).
   - **Formalization note on Theorem 4.2 and Corollary 4.3**: The two-value deviation assumption in `main.tex:281` is only needed for equality and is omitted in [`thm_3_convexAdjEnergy_ge`](Papers/arxiv_2304_00554/EnergyLowerBounds.lean#L653). Likewise, `main.tex:348` writes $s_1 = p_1 - \frac{2\alpha m}{n}$ without ruling out $s_1 = |p_n - \bar{p}|$; [`sortedConvexAdjAbsDev_zero_le_sqrt_cor1Const_div`](Papers/arxiv_2304_00554/EnergyLowerBounds.lean#L1226) avoids that step by applying symmetric [`lemma_5_symm_abs_eigenvalue_sub_trace_div_le`](Papers/arxiv_2304_00554/SpectralPrelims.lean#L491) to every eigenvalue.

3. **Non-regular branch of Corollary 4.6 (corollary of Theorem 4.5, `main.tex:399–415`)**
   - **Missing $\alpha^2$ factor (`main.tex:403`)**: The non-regular bound omits $\alpha^2$ in front of $(\Delta - \delta)^2 / 2$ (present in the proof at `main.tex:411`). On the star $K_{1, 12}$ at $\alpha = 0$ ($s_{12} = 0$), the stated RHS gives $169/24 > 4\sqrt{3} = E$. Proved in [`counterexample_cor_thm_4_missing_alpha_sq`](Papers/arxiv_2304_00554/EnergyCounterexamples.lean#L565).
   - **Denominator $\Delta - \frac{2\alpha m}{n}$ does not bound $s_0$ (`main.tex:403, 408, 413`)**: Because $s_0 = \max_i |p_i - \bar{p}|$ can be attained by $|p_n - \bar{p}|$ rather than $p_1 - \bar{p}$, even the $\alpha^2$-amended formula fails. On $K_{12} + v_0(5)$ (`cliquePendantGraph` on $13$ vertices, $71$ edges) at $\alpha = 13/14$, $s_{12} = 0$ (eigenvalue $71/7 = \bar{p}$ from true twins of degree $11$) and $E < 79/7 < 8565/728$, where $8565/728$ is the $\alpha^2$-amended bound with $\Delta - \bar{p}$ in the denominator.
   - **Counterexample and formalization**: [`counterexample_cor_thm_4_nonregular_bound`](Papers/arxiv_2304_00554/EnergyCounterexamples.lean#L654); amended bound proved via the signed Gershgorin upper bound [`nonregularAbsDevUpperBound`](Papers/arxiv_2304_00554/ZeroDevEnergyBounds.lean#L760) in [`cor_thm_4_nonregular_repaired_lt`](Papers/arxiv_2304_00554/ZeroDevEnergyBounds.lean#L1130) and [`cor_thm_4_nonregular_repaired`](Papers/arxiv_2304_00554/ZeroDevEnergyBounds.lean#L1217).

4. **Edgeless and disconnected equality cases in Theorem 4.8 and Corollaries 4.9–4.10 (`main.tex:429–494`)**
   - **Edgeless graphs (`m = 0`)**: For any nonempty edgeless graph (in particular $K_1$), $y = 0$ and $E = 0$, attaining equality in Theorem 4.8, Corollary 4.9 (omitted when $n = 1$), and Corollary 4.10. Disproved as exclusive of $K_2$ in [`counterexample_thm_5_empty`](Papers/arxiv_2304_00554/EnergyCounterexamples.lean#L984).
   - **Disconnected $1$-regular graphs in Corollary 4.10 (`main.tex:485–494`)**: Corollary 4.10 assumes only regularity (not connectedness) yet claims equality iff $G \cong K_2$. Any $1$-regular matching $\frac{n}{2}K_2$ (e.g. $2K_2$) attains equality $n(1-\alpha)\sqrt{2m/n} = 4(1-\alpha)$ without being isomorphic to $K_2$. Proved in [`counterexample_cor_thm_5_regular_two_k2`](Papers/arxiv_2304_00554/EnergyCounterexamples.lean#L1010) and repaired in [`thm_5_convexAdjEnergy_eq_iff`](Papers/arxiv_2304_00554/EnergyUpperBounds.lean#L601), [`cor_thm_5_connected_eq_iff_card_one_or_two`](Papers/arxiv_2304_00554/EnergyUpperBounds.lean#L826), [`cor_thm_5_regular_eq_iff`](Papers/arxiv_2304_00554/EnergyUpperBounds.lean#L858), and [`cor_thm_5_connected_regular`](Papers/arxiv_2304_00554/EnergyUpperBounds.lean#L872).

#### Minor Typographical Notes

- `main.tex:151` writes $A_\alpha \theta = \theta z$ for $A_\alpha z = \theta z$; `main.tex:251–270` writes $\sum_{1 \le i \le j \le n}$ for $\sum_{1 \le i < j \le n}$ and omits $\sum$ in `$= s_i^2$` (`L270`); `main.tex:391` requires $n \ge 4$ even for $K_{n/2, n/2}$ to have $s_{n-1} = 0$ (since $K_{1,1} = K_2$ has $s_1 = 1 - \alpha > 0$ for $\alpha < 1$); `main.tex:451` prints $f(\sqrt{y/n} + \sqrt{(n-1)(y-y/n)})$ instead of $f(\sqrt{y/n}) = \sqrt{y/n} + \sqrt{(n-1)(y-y/n)}$; and `main.tex:467` writes $2l + n = 0$ instead of $2l - n = 0$.

## Source & Attribution

- **Title**: *On the eigenvalues and energy of the $A_\alpha$-matrix of graphs*
- **Author(s)**: Nijara Konch, A. Bharali, S. Pirzada
- **Copyright**: Copyright © 2023 Nijara Konch, A. Bharali, S. Pirzada (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2304.00554 (`arXiv:2304.00554v1`); arXiv math.SP (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Complete compiled-source coverage**: Every definition, lemma, proposition, theorem, corollary, and concrete example in `main.tex` (`arXiv:2304.00554v1`, lines 1–526) is formalized strictly inside `namespace Papers.arxiv_2304_00554`.
- **Statement repairs and counterexamples**: Where statements in the preprint contain omitted hypotheses, sign inversions, missing factors, or incomplete equality characterizations (including Chen–Wang's bound without symmetry in Lemma 2.5, simplicity of the largest eigenvalue at $\alpha = 1$ in Proposition 2.7, Zagreb equality characterizations in Theorem 2.11 and Lemma 2.12, the SRG discriminant, multiplicity signs, and parameter conditions in Theorem 3.1, equality in Theorem 4.1, disconnected/two-eigenvalue/non-sufficient cases in Theorem 4.2, the non-regular branch of Corollary 4.6 following Theorem 4.5, and edgeless/disconnected equality cases in Theorem 4.8 and Corollaries 4.9–4.10), the formalized theorems give amended statements and [`Counterexamples.lean`](Papers/arxiv_2304_00554/Counterexamples.lean) and [`EnergyCounterexamples.lean`](Papers/arxiv_2304_00554/EnergyCounterexamples.lean) provide compiling finite-graph and matrix counterexamples documented in `## Formalization Notes`.

## Canonical Carriers and Reused Theory

The formalization uses canonical `Mathlib`, `TauCeti`, and `PaperLib` types and APIs directly:

- `SimpleGraph.convexAdjMatrix`, `SimpleGraph.convexAdjCharpoly`, `SimpleGraph.convexAdjSpectrum`, `SimpleGraph.isSymm_convexAdjMatrix`, `SimpleGraph.isHermitian_convexAdjMatrix` (`PaperLib.Combinatorics.SpectralGraph.ConvexLaplacian`)
- `SimpleGraph.convexAdjSpectralRadius`, `SimpleGraph.sortedConvexAdjEigenvalue` (`PaperLib.Combinatorics.SpectralGraph.ConvexAdjRadius`)
- `SimpleGraph.posSemidef_convexAdjMatrix`, `SimpleGraph.Connected.pos_of_convexAdjMatrix_mulVec_eq_smul`, `SimpleGraph.Connected.eq_maxEigenvalue_of_convexAdjMatrix_mulVec_eq_smul`, `SimpleGraph.Connected.exists_pos_unit_eigenvector_convexAdjMatrix` (`PaperLib.Combinatorics.SpectralGraph.ConvexAdjPositivity`)
- `SimpleGraph.IsBipartite.convexLapSpectrum_eq_convexAdjSpectrum`, `SimpleGraph.convexLapSpectrum_starGraph`, `SimpleGraph.convexLapSpectrum_completeBipartiteGraph` (`PaperLib.Combinatorics.SpectralGraph.ConvexLaplacianSpec`)
- `SimpleGraph.IsSRGWith`, `SimpleGraph.srgDiscriminant`, `SimpleGraph.srgEigPos`, `SimpleGraph.srgEigNeg`, `SimpleGraph.isSRGWith_cycleGraph_five`, `SimpleGraph.hasThreeEigenvalues_cycleGraph_four` (`PaperLib.Combinatorics.SpectralGraph.StronglyRegular`)
- `SimpleGraph.firstZagrebIndex`, `SimpleGraph.averageDegree`, `SimpleGraph.IsRegular`, `SimpleGraph.degreeVariance` (`PaperLib.Combinatorics.TopologicalIndex.{Degree,Irregularity}`)
- `Matrix.IsHermitian.eigenvalues₀_submatrix_le`, `Matrix.IsHermitian.eigenvalues₀_le_eigenvalues₀_submatrix`, `Matrix.IsHermitian.sum_eigenvalues₀_eq_re_trace`, `Matrix.IsHermitian.trace_pow_eq_sum_eigenvalues_pow`, `Matrix.IsHermitian.inf'_diag_sub_offDiagRowSum_le_minEigenvalue` (`TauCeti.Analysis.Matrix.{Eigenvalues.Interlacing,Spectrum}`, `PaperLib.Analysis.Matrix.BhatiaDavis`)
- `Matrix.blockEquitableMatrix`, `Matrix.blockEquitableQuotient` (`PaperLib.Combinatorics.WeightedSpectrum.Equitable`)

## Module Map

| Module | Source (`main.tex`) | Primary Declarations |
|:--- |:--- |:--- |
| `Papers.arxiv_2304_00554.Defs` | Intro, Sec 2 (`L62, L76–81`), Sec 4 (`L239–240, L339`) | `convexAdjMean`, `convexAdjDeviation`, `sortedConvexAdjAbsDev`, `convexAdjEnergy`, `convexAdjEnergyVar`, `cor1Const`, `convexAdjEigenspace`, `convexAdjMultiplicity`, isomorphism invariance |
| `Papers.arxiv_2304_00554.SpectralPrelims` | Sec 2 (`L70–108, L123–126`) | `lemma_1_*`, `lemma_2_*`, `lemma_3_oboudi_*`, `lemma_4_*`, `lemma_5_symm_*`, `proposition_1_*`, `proposition_2_*`, `theorem_1_1_cauchy_interlacing_*`, `lemma_bapat_srg_matrix_sq` |
| `Papers.arxiv_2304_00554.ZagrebBounds` | Sec 2 (`L94–96, L109–122`) | `lemma_6_de_caen`, `theorem_2_milovanovic_{ineq,eq_iff}`, `lemma_8_fath_tabar_{ineq,eq_iff}` |
| `Papers.arxiv_2304_00554.Eigenvalues` | Sec 3 (`L131–237`) | `srgConvexAdj{Discriminant,EigPos,EigNeg}`, `srg_convexAdjMatrix_quadratic_eq`, `srg_convexAdjSpectrum_eq`, `cycleGraph_five_srg_convexAdjSpectrum`, `minDegree_le_convexAdjSpectralRadius`, `convexAdjSpectralRadius_le_maxDegree`, `thm_1_regular_three_eigenvalues_iso_complete`, `thm_2_two_distinct_convexAdjEigenvalues_iff_*` |
| `Papers.arxiv_2304_00554.EnergyLowerBounds` | Sec 4 (`L242–371`) | `thm_2_1_convexAdjEnergy_*`, `thm_3_convexAdjEnergy_ge`, `thm_3_convexAdjEnergy_eq_*`, `sortedConvexAdjAbsDev_zero_le_sqrt_cor1Const_div`, `cor_1_convexAdjEnergy_*`, `cor_2_convexAdjEnergy_gt` |
| `Papers.arxiv_2304_00554.ZeroDevEnergyBounds` | Sec 4 (`L373–415`) | `thm_4_convexAdjEnergy_*`, `nonregularAbsDevUpperBound`, `convexAdjLowerGershgorin`, `sortedConvexAdjAbsDev_zero_le_nonregularUpperBound`, `cor_thm_4_regular`, `cor_thm_4_nonregular_repaired*` |
| `Papers.arxiv_2304_00554.RegularEnergyBounds` | Sec 4 (`L416–428`) | `cor_regular_zero_min_dev`, `cor_regular_pos_min_dev`, `cor_regular_piecewise`, `cor_regular_cycleGraph_five_zero` |
| `Papers.arxiv_2304_00554.EnergyUpperBounds` | Sec 4 (`L429–494`) | `thm_5_convexAdjEnergy_*`, `cor_thm_5_connected*`, `cor_thm_5_regular*`, `cor_thm_5_connected_regular` |
| `Papers.arxiv_2304_00554.Counterexamples` | Sec 2–3 (`main.tex`) | `pawGraph`, disjoint-sum helpers, and 9 spectral/Zagreb/SRG counterexamples backing `## Formalization Notes` |
| `Papers.arxiv_2304_00554.EnergyCounterexamples` | Sec 4 (`main.tex`) | `cliquePendantGraph`, equitable block charpoly lemma, and 7 energy-bound counterexamples backing `## Formalization Notes` |
| `Papers.arxiv_2304_00554` | Umbrella | Re-exports all 10 modules above |

## Verification

Verified with:

- `lake build`
- `lake exe runLinter --no-build`
- `lake exe module-system Papers.arxiv_2304_00554`
- `lake exe axioms --module Papers.arxiv_2304_00554`
