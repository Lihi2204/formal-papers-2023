# Semicontraction and Synchronization of Kuramoto-Sakaguchi Oscillator Networks

Formalization in Lean 4 of *Semicontraction and Synchronization of Kuramoto-Sakaguchi Oscillator Networks* by Robin Delabays and Francesco Bullo (`arXiv:2303.10127v2`, IEEE Control Systems Letters, 2023).

## Scope

All analytical results in Sections II–V and Appendices A–B of `arXiv:2303.10127v2` are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Formalized**: weighted graph Laplacians and algebraic connectivity; Kuramoto–Sakaguchi oscillator dynamics and synchronous states; counterclockwise phase differences, cycle winding vectors, and $\gamma$-cohesive winding cells $\Gamma(u, \gamma)$; the $(\ell_2, \Pi_n)$ consensus seminorm and consensus logarithmic seminorm $\mu_{2,\Pi_n}$; odd/even Jacobian bounds (Lemmas 1 and 2); local strong infinitesimal semicontractivity (Theorem 3) with a corrected explicit positive semicontraction rate and $\varphi = 0$ Kuramoto limit; polytopic coordinates $P_u$ and $\overline{P}_{u,\gamma}$; reduced dynamics $\tilde{f}(z)$, reduced Jacobian identity $D\tilde{f}(z) = R\,Df(x)\,R^\top$, and exponential contraction of reduced trajectories; uniqueness of reduced equilibria (Lemma 5); and at-most-uniqueness of synchronous states in $\Gamma(u, \gamma)$ (Theorem 4).
- **Not formalized**: illustrative numerical figures (`flow5red.pdf` in Figure 1, `heatmap-13-0.01.pdf` in Figure 2, and `bounds.pdf` in Figure 3).
- **Boundary and sign clarifications**: minor sign and endpoint conventions in `arXiv:2303.10127v2` (detailed under `## Formalization Notes` below) are handled explicitly in the theorem hypotheses and definitions.

## Section-to-Module Mapping

| Paper Section | Lean Module | Key Declarations |
|---|---|---|
| Section II: Model, winding cells, cohesive sets | `Papers/arxiv_2303_10127/Model.lean` | `weightedLaplacian`, `algebraicConnectivity_pos`, `ksField`, `IsSynchronousState`, `isSynchronousState_synchronousTrajectory`, `dcc`, `windingVector`, `windingCell`, `cohesiveSet`, `cohesiveWindingCell` |
| Section III: Consensus seminorm & logarithmic seminorm | `Papers/arxiv_2303_10127/ConsensusSeminorm.lean` | `consensusProj`, `ConsensusBasisMatrix`, `consensusNorm`, `consensusLogNorm`, `consensusLogNorm_le_opNorm`, `consensusLogNorm_eq_lpLogNorm`, `consensusLogNorm_eq_half_maxEigenvalue`, `consensusLogNorm_le_iff_posSemidef`, `consensusLogNorm_isLeast_lmi`, `consensusLogNorm_neg_weightedLaplacian` |
| Section IV: Lemmas 1–2 & Theorem 3 | `Papers/arxiv_2303_10127/Semicontraction.lean` | `ksOddJacobian`, `ksEvenJacobian`, `ksJacobian`, `consensusLogNorm_ksOddJacobian_le` (Lemma 1), `consensusLogNorm_ksEvenJacobian_le` (Lemma 2), `maxCohesivenessAngle`, `semicontractionRate`, `consensusLogNorm_ksJacobian_le` (Theorem 3), `consensusLogNorm_ksJacobian_le_zero_frustration` |
| Section V & Appendices A–B: Lemma 5 & Theorem 4 | `Papers/arxiv_2303_10127/AtMostUniqueness.lean` | `CycleSpaceData`, `windingPolytope`, `openCohesivePolytope`, `closedCohesivePolytope`, `windingProj`, `reducedKsField`, `exists_preimage_and_hasFDerivAt_reducedKsField`, `isStronglyContractingAutonomousOn_reducedKsField`, `norm_sub_le_exp_mul_of_mem_closedCohesivePolytope`, `atMostUnique_fixedPoint_closedCohesivePolytope` (Lemma 5), `atMostUnique_synchronousState_in_cohesiveWindingCell` (Theorem 4) |
| Non-vacuity witnesses & formalization-note counterexamples | `Papers/arxiv_2303_10127/Witnesses.lean` | `nonvacuity_k3_synchronous_state`, `nonvacuity_k3_nontrivial_phase_synchronous_state`, `witness_k3_even_jacobian`, `witness_k3_reduced_fixed_point`, `erratum_eq19_even_jacobian_sign`, `erratum_thm3_boundary_frustration`, `erratum_unnumbered_contraction_rate_sign`, `erratum_pug_boundary_strict_inequality`, `erratum_eq20_odd_jacobian_eigenvalue_sign` |

## Formalization Notes

The formalization resolves five minor sign, boundary, and notation discrepancies in `arXiv:2303.10127v2`, each verified by a formal counterexample and a repaired statement under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Sign convention in Eq. (23) for the even Jacobian (Section IV, `arXiv:2303.10127v2`)**:
   Differentiating $f^e_i(x) = -\sum_{j=1}^n s_{ij}[1 - \cos(x_i - x_j)]$ yields $\partial f^e_i / \partial x_j = +s_{ij}\sin(x_i - x_j)$ ($j \neq i$) and $\partial f^e_i / \partial x_i = -\sum_{k=1}^n s_{ik}\sin(x_i - x_k)$, whereas Eq. (23) prints the negated matrix $-Df^e(x)$ (inherited on the diagonal in the proof of Lemma 2). `Papers.arxiv_2303_10127.erratum_eq19_even_jacobian_sign` (referencing Eq. (23) despite the legacy `eq19` suffix) exhibits on unit-weight $K_2$ at $\varphi = \pi/2$ and $x = (0, \pi/2)$ that $Df^o(x) + Df^e_{\mathrm{printed}}(x) \neq Df(x)$ (Eq. (24)). `Papers.arxiv_2303_10127.ksEvenJacobian` uses the exact partial derivatives of `ksEvenField`, satisfying `hasFDerivAt_ksEvenField` and `ksJacobian = ksOddJacobian + ksEvenJacobian`.

2. **Frustration interval endpoints $\varphi \in \{0, \pi/2\}$ in Theorem 3 (Section IV, `arXiv:2303.10127v2`)**:
   Theorem 3 states $\varphi \in [0, \pi/2]$ with $\bar{\gamma} = \arctan[\lambda_2 / (d_{\max}\tan\varphi)] \in (0, \pi/2)$ in Eq. (34). At $\varphi = 0$, $\tan 0 = 0$ divides by zero in Eq. (34); at $\varphi = \pi/2$, $\cos(\pi/2) = 0$ leaves $Df(0)$ skew-symmetric with $\mu_{2,\Pi_n}(Df(0)) = 0$. `Papers.arxiv_2303_10127.erratum_thm3_boundary_frustration` verifies on $K_2$ at $\varphi = \pi/2$, $\gamma = \pi/4$ that $0 \in \Delta_G(\pi/4)$ while $\mu_{2,\Pi_2}(Df(0)) = 0$. Accordingly, `Papers.arxiv_2303_10127.consensusLogNorm_ksJacobian_le` (Theorem 3) and `Papers.arxiv_2303_10127.atMostUnique_synchronousState_in_cohesiveWindingCell` (Theorem 4) take $\varphi \in (0, \pi/2)$ (and $|V| \ge 2$), while `Papers.arxiv_2303_10127.consensusLogNorm_ksJacobian_le_zero_frustration` separately establishes the $\varphi = 0$ Kuramoto bound $\mu_{2,\Pi_n}(Df(x)) \le -\cos(\gamma)\lambda_2(L_G)$.

3. **Sign and exponent typo in the unnumbered contraction-rate formula (Section IV, `arXiv:2303.10127v2`)**:
   Expanding $\cos\varphi\cos\gamma\lambda_2 - \sin\varphi\sin\gamma d_{\max}$ via $\tan(\bar{\gamma}-\gamma) = (\tan\bar{\gamma}-\tan\gamma)/(1 + \tan\bar{\gamma}\tan\gamma)$ gives
   $$c = \cos\varphi\cos\gamma\tan(\bar{\gamma}-\gamma)\frac{d_{\max}^2\tan^2\varphi + \lambda_2^2}{d_{\max}\tan\varphi + \lambda_2\tan(\bar{\gamma}-\gamma)} > 0,$$
   whereas the unnumbered remark after Theorem 3 prints minus signs in both numerator and denominator and $\lambda_2$ instead of $\lambda_2^2$. `Papers.arxiv_2303_10127.erratum_unnumbered_contraction_rate_sign` proves on $K_2$ ($d_{\max} = 1$, $\lambda_2 = 2$) at $\varphi = \pi/6$, $\gamma = \pi/3 \in (0, \bar{\gamma})$ that the printed expression is strictly negative. `Papers.arxiv_2303_10127.semicontractionRate` and `Papers.arxiv_2303_10127.semicontractionRate_eq_tan` formalize the corrected positive rate.

4. **Strict versus non-strict inequality in the image polytope $P_{u,\gamma}$ (Appendix A vs. Section II-B, `arXiv:2303.10127v2`)**:
   The cohesive set $\Delta_G(\gamma)$ uses $|\mathrm{d}_{\mathrm{cc}}(x_i, x_j)| \le \gamma$, whereas Eq. (41) (Appendix A) defines $P_{u,\gamma}$ with strict inequality $< \gamma$. `Papers.arxiv_2303_10127.erratum_pug_boundary_strict_inequality` shows on $K_2$ with $\gamma = \pi/4$ that $x = (\pi/4, 0) \in \Gamma(0, \pi/4)$ while $\mathrm{proj}_0(x) \notin P_{0,\pi/4}$. `Papers.arxiv_2303_10127.AtMostUniqueness` defines both `openCohesivePolytope` ($P_{u,\gamma}$) and `closedCohesivePolytope` ($\overline{P}_{u,\gamma}$), proves $\mathrm{proj}_u(\Gamma(u, \gamma)) \subseteq \overline{P}_{u,\gamma}$ (`windingProj_mem_closedCohesivePolytope`), and proves Lemma 5 on both domains.

5. **Missing minus signs in the intermediate eigenvalue identity (Section IV, `arXiv:2303.10127v2`)**:
   Since $-Df^o(x)$ is a positive-weight Laplacian, Eq. (20) gives $\mu_{2,\Pi_n}(Df^o(x)) = -\lambda_2(-Df^o(x))$ (and $\lambda_2(-Df^o(x)) = \lambda_2(\cos\varphi\cos\gamma\,L_{\mathcal{G}} - L(x))$ in Eq. (29)), whereas Eq. (26) prints $\mu_{2,\Pi_n}(Df^o(x)) = \lambda_2(Df^o(x))$. `Papers.arxiv_2303_10127.erratum_eq20_odd_jacobian_eigenvalue_sign` (referencing Eq. (26) despite the legacy `eq20` suffix) verifies on $K_2$ at $\varphi = 0$, $x = 0$ that $\mu_{2,\Pi_2}(Df^o(0)) < 0$ while the second ascending eigenvalue of $Df^o(0)$ is $0$. `Papers.arxiv_2303_10127.consensusLogNorm_ksOddJacobian_le` (Lemma 1) applies `consensusLogNorm_neg_weightedLaplacian` to $-Df^o(x)$ with the exact sign.

## Source & Attribution

- **Title**: Semicontraction and Synchronization of Kuramoto-Sakaguchi Oscillator Networks
- **Authors**: Robin Delabays, Francesco Bullo
- **Source**: [arXiv:2303.10127](https://arxiv.org/abs/2303.10127) (`arXiv:2303.10127v2`), published in *IEEE Control Systems Letters*, 2023, DOI: [10.1109/LCSYS.2023.3275169](https://doi.org/10.1109/LCSYS.2023.3275169)
- **Copyright**: Copyright © 2023 the author(s), retained under the source license
- **License**: [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) ([Legal Code](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (see Section 5 of the [CC BY 4.0 Legal Code](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modification / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2303_10127.lean`, `Papers/arxiv_2303_10127/*.lean`, and `README.md`) is an AI-generated adaptation translating the mathematical definitions, lemmas, and theorems of `arXiv:2303.10127v2` into Lean 4.
- **Non-Endorsement**: No endorsement by the original authors or publisher is implied.
