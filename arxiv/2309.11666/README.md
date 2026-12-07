# Error Estimate for Regularized Optimal Transport Problems via Bregman Divergence

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Keiichi Morikuni, Koya Sakakibara, and Asuka Takatsu**, *Error estimate for regularized optimal transport problems via Bregman divergence* (`arXiv:2309.11666`, revision dated `2025-04-09`, `main.tex`).

## Scope & Verification Status

All mathematical definitions, assumptions, lemmas, propositions, theorems, remarks, analytical generator examples, and appendices in Sections 1–5 and Appendices A–E of `main.tex` are formalized and verified in Lean 4 with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Section 6 reports empirical MATLAB `fmincon` numerical simulation plots (`gammainc.pdf`, `erfc.pdf`, `Fermi-Dirac.pdf`) rather than mathematical theorems. Six mathematical discrepancies in the source preprint are documented with compiling counterexamples and adjusted formulations in `## Formalization Notes`.

## Module Map

| Module | Source Coverage | Main Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2309_11666/TransportPolytope.lean` | Section 1 (Assumption 1.2, Definition 1.5), Section 2 (Lemma 2.2, Subsection 2.1), Section 3, Subsection 4.2, Appendix B | `probSimplex`, `transportPlans`, `transportVertices`, `convexHull_transportVertices`, `IsNontrivialTransport`, `suboptimalityGap`, `exists_optimal_suboptimal_decomposition` |
| `Papers/arxiv_2309_11666/ScalarBregman.lean` | Section 1 (Definition 1.1, Assumption 1.3, Definition 1.6), Section 2 (Lemma 2.1, Subsections 2.2–2.3), Section 3 (Lemmas 3.1–3.3), Appendices A, C, D | `IsBregmanGen`, `scalarBregman`, `IsRegularBregmanGen`, `derivInv`, `concavityIndex`, `concavityIndexSup`, `exists_derivInv_le_exp`, `scalarBregmanReal_convex_comb_ge`, `neg_symm_gen_le_curvatureBoundScalar` |
| `Papers/arxiv_2309_11666/ErrorEstimate.lean` | Section 1 (Definitions 1.4 and 1.6, Theorem 1.7), Subsections 2.1–2.4, Section 3, Subsection 4.1 | `vecBregman`, `planBregman`, `bregmanRadius`, `regPlan`, `regPlan_mem_intrinsicInterior_iff_unitDerivZero_eq_bot`, `tendsto_regPlan_zero`, `regAdmissibleInterval_nonempty`, `regTransport_error_le` |
| `Papers/arxiv_2309_11666/NormalizationEquivalence.lean` | Section 4, Subsection 4.1 (Normalization), Remark 4.3 | `existsUnique_normalized_affineGen`, `tfae_affineGen_vecBregman`, `eqOn_concavityIndex_iff_iteratedDeriv_two`, `tfae_affineGen_vecBregman_concavityIndex`, `regPlan_smul_cost`, `regPlan_smul_cost_inv_ne` |
| `Papers/arxiv_2309_11666/ConcavityIndexCounterexample.lean` | Section 4, Subsection 4.1 (`a.e.` finiteness in `(C) => (C2)`) | `exists_isC2PosGen_eqOn_concavityIndex_ae_finite_not_iteratedDeriv_two` |
| `Papers/arxiv_2309_11666/DomainScaling.lean` | Section 4, Subsection 4.2 (Scaling), Subsection 4.3 (Data scaling) | `domainScaledGen`, `isRegularBregmanGenOn_domainScaledGen`, `existsUnique_isMinOn_regObjectiveOn_domainScaledGen`, `regTransport_error_le_domainScaledGen`, `existsUnique_isMinOn_regObjectiveOn_mismatched` |
| `Papers/arxiv_2309_11666/DeformedGenerators.lean` | Section 1, Subsection 4.1 (Assumption 4.1, Remark 4.2), Section 5 (Subsections 5.1–5.4) | `IsDeformedLogGen`, `integralGen`, `scalarBregmanReal_integralGen_eq_double_integral`, `klUnitGen`, `fermiDiracGen`, `qLogReal`, `powerLogGen`, `incompleteGammaGen`, `erfcInvGen`, `scaledErfcGen` |
| `Papers/arxiv_2309_11666/ModelKL.lean` | Section 1, Subsection 5.1 (Model KL Case and Weed's Theorem 5) | `shannonEntropy`, `shannonEntropyPlan`, `vecBregmanReal_klUnitGen`, `planBregmanReal_klUnitGen_eq_shannonEntropy`, `bregmanRadius_klUnitGen_eq_shannonEntropy`, `regAdmissibleInterval_klUnitGen`, `regTransport_error_le_klUnitGen` |
| `Papers/arxiv_2309_11666/ScalingKL.lean` | Section 4, Subsection 4.3 (Proposition 4.4), Appendix E | `eqOn_klUnitGen_of_vecBregman_scaled`, `inv_mul_bregmanRadiusOn_le`, `inv_mul_bregmanRadiusOn_forall_eq_iff_klUnitGen`, `exists_isRegularBregmanGen_bregmanRadiusOn_eq_not_affine_klUnitGen` |

## Formalization Notes

Formalized from Keiichi Morikuni, Koya Sakakibara, and Asuka Takatsu, *Error estimate for regularized optimal transport problems via Bregman divergence* (`arXiv:2309.11666`, revision dated `2025-04-09`, `main.tex`).

1. **Concavity-index characterization without boundary divergence (Subsection 2.3, `main.tex` lines 511–514)**
   - *Source statement*: For $U \in C^2((0, 1))$ satisfying $U'' > 0$ on $(0, 1)$, $Q_U = 1$ is equivalent to $r \mapsto r U''(r)$ being non-decreasing on $(0, 1)$.
   - *Mathematical discrepancy*: Without the boundary divergence condition $\lim_{h \downarrow 0} U'(h) = -\infty$ stated earlier in Subsection 2.3, $Q_U = 1$ can fail when $r \mapsto r U''(r)$ is non-decreasing.
   - *Counterexample*: For $U(r) = r^2$, one has $U \in C^2((0, 1))$, $U''(r) = 2 > 0$, and $r \mapsto r U''(r) = 2r$ strictly increasing, whereas $q_U(r) = 0$ on $(0, 1)$ and hence $Q_U = 0 \ne 1$ (`Papers.arxiv_2309_11666.concavityIndexSup_sq_eq_zero` in `Papers/arxiv_2309_11666/ScalarBregman.lean`).
   - *Formalized repair*: For $U \in C^2((0, 1))$ with $U'' > 0$, non-decreasingness of $r \mapsto r U''(r)$ is equivalent to $Q_U \le 1$ (`concavityIndexSup_le_one_iff_monotoneOn`), and adding $\lim_{h \downarrow 0} U'(h) = -\infty$ yields $1 \le Q_U$ (`one_le_concavityIndexSup`) and hence $Q_U = 1$ (`concavityIndexSup_eq_one_iff_monotoneOn`).

2. **Cost-scaling trade-off relation (Section 4, Remark 4.3, `main.tex` lines 1091–1098)**
   - *Source statement*: $\Pi^U(C, x, y, \varepsilon) = \Pi^U(\lambda C, x, y, \lambda^{-1} \varepsilon)$ for $\lambda > 0$.
   - *Mathematical discrepancy*: Since $\langle \lambda C, \Pi \rangle + (\lambda \varepsilon) D_U(\Pi, x \otimes y) = \lambda (\langle C, \Pi \rangle + \varepsilon D_U(\Pi, x \otimes y))$, scaling $C$ by $\lambda > 0$ preserves the regularized minimizer when $\varepsilon$ is multiplied by $\lambda$, not $\lambda^{-1}$.
   - *Counterexample*: For any regular Bregman generator $U$, uniform marginals $x = y = (1/2, 1/2) \in \mathcal{P}_2$, cost matrix $C = I_2$, $\varepsilon = 1$, and $\lambda = 2$, we have $\Pi^U(C, x, y, 1) \ne \Pi^U(2 C, x, y, 2^{-1})$ (`Papers.arxiv_2309_11666.regPlan_smul_cost_inv_ne` in `Papers/arxiv_2309_11666/NormalizationEquivalence.lean`).
   - *Formalized repair*: $\Pi^U(\lambda C, x, y, \lambda \varepsilon) = \Pi^U(C, x, y, \varepsilon)$ for all $\lambda > 0$ (`regPlan_smul_cost`).

3. **Reference coupling in unit-simplex objective scaling (Section 4, Subsection 4.2, `main.tex` line 1220)**
   - *Source statement*: In the second line of the argmin scaling display in Subsection 4.2, the inner problem over $\Pi(x, y)$ writes $D_U(\widetilde{\Pi}, a^{-1} x \otimes y)$.
   - *Mathematical discrepancy*: For $\widetilde{\Pi} \in \Pi(x, y)$, the reference coupling in $\Pi(x, y)$ is $x \otimes y$; for $a \ne 1$, $a^{-1}(x \otimes y)$ has total mass $a^{-1} \ne 1$ and does not belong to $\Pi(x, y)$.
   - *Counterexample*: For $a > 0$ with $a \ne 1$, $x \in \mathcal{P}_I$, and $y \in \mathcal{P}_J$, $a^{-1}(x \otimes y) \notin \Pi(x, y)$, and when $0 < a < 1$ with $x_i = y_j = 1$ some entry exceeds $1$ (`Papers.arxiv_2309_11666.prodPlan_inv_smul_not_le_one` in `Papers/arxiv_2309_11666/DomainScaling.lean`).
   - *Formalized repair*: The unit-simplex problem uses $D_U(\Pi, x \otimes y)$, and the unique minimizer on $\Pi(a x, a y)$ is $a \Pi^U(C, x, y, \varepsilon)$ (`existsUnique_isMinOn_regObjectiveOn_domainScaledGen`).

4. **Missing prefactor $\widetilde{a}$ in mismatched-scaling $\mathrm{argmin}$ identity (Section 4, Subsection 4.3, `main.tex` lines 1359–1360)**
   - *Source statement*: $\mathrm{argmin}_{\widetilde{\Pi} \in \Pi(\widetilde{a} x, \widetilde{a} y)} (\langle C, \widetilde{\Pi} \rangle + \varepsilon D_{W_b^a}(\widetilde{\Pi}, \widetilde{a} x \otimes y)) = \mathrm{argmin}_{\Pi \in \Pi(x, y)} (\langle C, \Pi \rangle + \varepsilon D_{W_b^{a / \widetilde{a}}}(\Pi, x \otimes y))$.
   - *Mathematical discrepancy*: The left-hand side is a subset of $\Pi(\widetilde{a} x, \widetilde{a} y)$ (total mass $\widetilde{a}$), whereas the right-hand side is a subset of $\Pi(x, y)$ (total mass $1$).
   - *Counterexample*: For any $\widetilde{a} > 0$ with $\widetilde{a} \ne 1$, the unit-mass minimizer $\Pi^{W_b^{a / \widetilde{a}}}(C, x, y, \varepsilon)$ does not belong to $\Pi(\widetilde{a} x, \widetilde{a} y)$ (`Papers.arxiv_2309_11666.regPlan_mismatched_not_mem_transportPlans_of_ne_one` in `Papers/arxiv_2309_11666/DomainScaling.lean`).
   - *Formalized repair*: Multiplying the right-hand side by $\widetilde{a}$ yields the unique minimizer $\widetilde{a} \Pi^{W_b^{a / \widetilde{a}}}(C, x, y, \varepsilon) \in \Pi(\widetilde{a} x, \widetilde{a} y)$ (`existsUnique_isMinOn_regObjectiveOn_mismatched`).

5. **Scale ordering, quantifier scope, and domain restriction in scaled Bregman radius monotonicity (Section 4, Subsection 4.3, `main.tex` lines 1419–1425)**
   - *Source statement*: For $\widetilde{a} > 0$ and $a \in (0, 1)$, $\widetilde{a}^{-1} \mathfrak{D}_U(\widetilde{a} x, \widetilde{a} y) \le a^{-1} \mathfrak{D}_U(a x, a y)$ holds with equality if and only if $U = (U_o)_{\lambda, \mu_0, \mu_1}$ for some $\mu_0, \mu_1 \in \mathbb{R}$ and $\lambda > 0$.
   - *Mathematical discrepancy*: Three conditions are needed: (i) $0 < \widetilde{a} < a \le 1$ (if $\widetilde{a} = a$ equality holds trivially for every $U$, and if $\widetilde{a} > a$ the inequality reverses); (ii) universal quantification over all $(x, y) \in \mathcal{P}_I \times \mathcal{P}_J$ with $I, J \ge 2$ rather than a fixed pair $(x, y)$; and (iii) affine equivalence to $U_o$ on $[0, a]$ rather than all of $[0, 1]$, since values of $U$ above $a$ do not enter $\mathfrak{D}_U(\widetilde{a} x, \widetilde{a} y)$ or $\mathfrak{D}_U(a x, a y)$.
   - *Counterexample*: With $x = y = (1/2, 1/2) \in \mathcal{P}_2$, $\widetilde{a} = 1/4 < a = 1/2$, and regular generator $U(r) = U_o(r) + \max(0, r - 1/4)^4$, equality $(1/4)^{-1} \mathfrak{D}_U((1/4) x, (1/4) y) = (1/2)^{-1} \mathfrak{D}_U((1/2) x, (1/2) y)$ holds while $U$ is not affine to $U_o$ on $[0, 1/2]$ (`Papers.arxiv_2309_11666.exists_isRegularBregmanGen_bregmanRadiusOn_eq_not_affine_klUnitGen` in `Papers/arxiv_2309_11666/ScalingKL.lean`).
   - *Formalized repair*: For $0 < \widetilde{a} \le a \le 1$, $\widetilde{a}^{-1} \mathfrak{D}_U(\widetilde{a} x, \widetilde{a} y) \le a^{-1} \mathfrak{D}_U(a x, a y)$ holds for all $(x, y) \in \mathcal{P}_I \times \mathcal{P}_J$ (`inv_mul_bregmanRadiusOn_le`), and when $0 < \widetilde{a} < a \le 1$ and $I, J \ge 2$, equality holds for all $(x, y) \in \mathcal{P}_I \times \mathcal{P}_J$ if and only if $U$ agrees with an affine transformation of $U_o$ on $[0, a]$ (`inv_mul_bregmanRadiusOn_forall_eq_iff_klUnitGen`).

6. **Almost-everywhere finiteness of the concavity index in `(C) => (C2)` (Section 4, Subsection 4.1, `main.tex` lines 1011–1013)**
   - *Source statement*: For $U, W \in C([0, 1]) \cap C^1((0, 1]) \cap C^2((0, 1))$ with $U'', W'' > 0$ on $(0, 1)$, if $q_U, q_W$ are finite almost everywhere on $(0, 1)$, then $q_U = q_W$ on $(0, 1)$ implies $W'' = \lambda U''$ for some $\lambda > 0$.
   - *Mathematical discrepancy*: Finiteness of $q_U$ and $q_W$ almost everywhere on $(0, 1)$ does not rule out singular-continuous variations of $\log U''$ and $\log W''$ supported on a null set (such as the ternary Cantor set), so `(C)` does not imply `(C2)` for general $C^2$ strictly convex generators under only `a.e.` finiteness.
   - *Counterexample*: Taking $c$ to be the standard ternary Cantor function and defining $U, W \in C^2([0, 1])$ by $U''(r) = \exp(-c(r))$ and $W''(r) = \exp(-2 c(r))$, both $U$ and $W$ satisfy `IsC2PosGen`, $q_U = q_W$ holds everywhere on $(0, 1)$ (both equal $0$ outside the Cantor set and agree in $\{0, +\infty\}$ on it), and $q_U, q_W$ are finite almost everywhere on $(0, 1)$, yet $W'' / U'' = \exp(-c)$ is non-constant (`Papers.arxiv_2309_11666.exists_isC2PosGen_eqOn_concavityIndex_ae_finite_not_iteratedDeriv_two` in `Papers/arxiv_2309_11666/ConcavityIndexCounterexample.lean`).
   - *Formalized repair*: Replacing `a.e.` finiteness by finiteness of $q_U$ and $q_W$ outside a countable subset of $(0, 1)$ restores `(C) <=> (C2)` for all $C^2$ generators with $U'', W'' > 0$ (`eqOn_concavityIndex_iff_iteratedDeriv_two` and `tfae_affineGen_vecBregman_concavityIndex` in `Papers/arxiv_2309_11666/NormalizationEquivalence.lean`); when $U, W \in C^3((0, 1))$, $q_U$ and $q_W$ are finite everywhere on $(0, 1)$ (`eqOn_concavityIndex_iff_iteratedDeriv_two_of_contDiffOn_three`).

## Source & Attribution

- **Title**: *Error estimate for regularized optimal transport problems via Bregman divergence*
- **Author(s)**: Keiichi Morikuni, Koya Sakakibara, Asuka Takatsu
- **Copyright**: Copyright © 2023 Keiichi Morikuni, Koya Sakakibara, Asuka Takatsu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2309.11666 (`arXiv:2309.11666v2`, revision dated `2025-04-09`, originally posted 2023); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
