# Formalization of `arXiv:2312.06202v1`

This directory contains a complete Lean 4 formalization of the mathematical definitions, theorems, corollaries, lemmas, optimization surrogates, KKT characterizations, and convergence proofs from:

> Yitong Wang, Chang Liu, and Jun Zhao, *"Transforms for Multiplicative and Fractional Programming with Broad Applications in Edge Computing and Communication Networks"*, [`arXiv:2312.06202v1`](https://arxiv.org/abs/2312.06202) (2023).

All declarations live in `namespace Papers.arxiv_2312_06202` and verify strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no additional axioms. Three mathematical discrepancies found in the compiled source statements (Corollary 3, Corollary 4 / Appendix B, and Appendix D) are documented with compiling Lean 4 counterexamples and proved sharp repairs (summarized below and detailed in [Formalization Notes](#formalization-notes)).

## Source & Attribution

- **Title**: *Transforms for Multiplicative and Fractional Programming with Broad Applications in Edge Computing and Communication Networks*
- **Author(s)**: Yitong Wang, Chang Liu, Jun Zhao
- **Copyright**: Copyright © 2023 Yitong Wang, Chang Liu, Jun Zhao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2312.06202 (`arXiv:2312.06202v1`); arXiv cs.CC (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Source version**: Pinned to `arXiv:2312.06202v1` (`main.tex`, 1,452 compiled lines up to `\end{document}`). Post-`\end{document}`, commented-out, and `\iffalse...\fi` blocks are excluded.
- **Canonical carriers**: Convexity, Fréchet derivatives, and KKT conditions use Mathlib's `Convex`, `ConvexOn`, `ConcaveOn`, `HasFDerivAt`, `fderiv`, `HasDerivAt`, `deriv`, `EuclideanSpace ℝ (Fin d)`, `TauCeti.HasSlaterCondition`, and `Optimization.NonlinearProgram`.
- **Non-theorem sections**: Section V ("Experimental Comparioson", `main.tex:1102–1152`, figures `fig1.eps`, `fig2.eps`, `fig3.eps`, `fig8.eps`, `result2_1.eps`) reports numerical simulation plots, and Section VI ("Conclusion", `main.tex:1160–1161`) summarizes the paper in prose; neither introduces additional mathematical claims.
- **Compiled discrepancies repaired**:
  1. **Corollary 3 (`Simplified Transform`)**: `exists_simplifiedAux_gt_min_updatedSurrogate` shows that `y = B(x)/(2A(x))` with fixed `c > 0` fails to minimize `F_update(x, y)` over `y ≥ 0` or match `A(x)B(x)`. Sharp repairs (`c = 0`, `c → 0⁺`, and `updatedAux` for fixed `c > 0`) are proved in [`UpdatedTransform.lean`](Papers/arxiv_2312_06202/UpdatedTransform.lean).
  2. **Corollary 4 & Appendix B**: `exists_boundary_zero_not_isMinOn_updatedSurrogate` shows that boundary zeros `B_k(x*) = 0` prevent exact global-minimizer equivalence for any fixed `c₁ > 0`. Exact equivalence on `B_k > 0` and convergence as `c₁ → 0⁺` on `B_k ≥ 0` are proved in [`UpdatedTransform.lean`](Papers/arxiv_2312_06202/UpdatedTransform.lean).
  3. **Appendix D**: `exists_assocSurrogatePrinted_lt_assocCoupledObj` shows that the printed Appendix D surrogate omits `c_n` in `\widetilde{O}_n` and `\widetilde{U}_n` and omits `∑_j x_{j,m}` in `\widetilde{S}_n`, failing majorization. The repaired surrogate `assocSurrogateExact` is proved convex, globally majorizing, exact on the positive locus, and monotone decreasing along Algorithms 5 and 6 in [`UserAssociationSurrogate.lean`](Papers/arxiv_2312_06202/UserAssociationSurrogate.lean).

## Module Map

| Module | Paper Section(s) | Highlights |
| :--- | :--- | :--- |
| [`Papers/arxiv_2312_06202.lean`](Papers/arxiv_2312_06202/) | Full paper | Umbrella module re-exporting all six formalization modules |
| [`UpdatedTransform.lean`](Papers/arxiv_2312_06202/UpdatedTransform.lean) | Section III, Appendices A & B | `updatedSurrogate`, Properties (P1)–(P5), Theorem 3 + Footnote 2, Corollary 3, Corollary 4, Algorithm 2 (`IsUpdatedAlgoSeq`), Corollary 3 & 4 counterexamples/repairs, `Fin 2` witness |
| [`FractionalTransform.lean`](Papers/arxiv_2312_06202/FractionalTransform.lean) | Sections II-A & II-B | Definitions 1–2, Lemma 1, Slater KKT characterization, Theorem 1, Assumption 1, Algorithm 1 (`ZhaoFPAOSeq`), Corollary 1 (`ZhaoFPSumAOSeq`), AO convergence-to-KKT theorems, `Fin 2` witness |
| [`MultiplicativeTransform.lean`](Papers/arxiv_2312_06202/MultiplicativeTransform.lean) | Section II-C | Theorem 2 (`ZhaoMPAOSeq`), Corollary 2 (`ZhaoMPSumAOSeq`), LICQ/Slater and AO convergence-to-KKT theorems, non-convex simplex `Fin 2` witness |
| [`PartialOffloading.lean`](Papers/arxiv_2312_06202/PartialOffloading.lean) | Section IV-A, Appendix C | Partial offloading cost model, `offloadingSurrogate`, Algorithm 3, Lagrangian partial derivatives (`hasDerivAt_offloadingLagrangian_*`), `IsOffloadingKKT`, Theorem 4, Algorithm 4 (IVT multiplier `δ*`), slack/binding `Fin 2` witness |
| [`UserAssociation.lean`](Papers/arxiv_2312_06202/UserAssociation.lean) | Section IV-B (part 1) | `HeterogeneousEdgeNetwork`, Problem `user` (`C1`–`C8`), binary equivalence, SCA penalty linearization `H(x \| x^{(i)})`, decomposition `Q_n = O_n + S_n + U_n + V_n`, `convexOn_wirelessFactor_sq` |
| [`UserAssociationSurrogate.lean`](Papers/arxiv_2312_06202/UserAssociationSurrogate.lean) | Section IV-B (part 2), Appendix D | `assocConvexDomain`, Theorem 5, Appendix D printed counterexample, repaired `assocSurrogateExact`, `sbsConstraintSurrogate`, `assocSubproblemFeasibleSet`, `assocSubproblemObj`, Algorithms 5 & 6 (`IsInterAssocSeq`, `IsIntraAssocSeq`), `Fin 2` witness |

## Formalization Notes

This document records mathematical discrepancies identified in the compiled LaTeX source `main.tex` (`arXiv:2312.06202v1`) during Lean 4 formalization, together with machine-checked counterexamples and sharp repaired formulations proved under standard Lean axioms.

### 1. Corollary 3 (`Simplified Transform`, `main.tex:554–560`)

- **Statement in source**: Corollary 3 (`Simplified Transform`, `main.tex:554–560`) considers `F_{\mathrm{update}}(\boldsymbol{x}, y) := [A(\boldsymbol{x})]^2 (y + c) + \frac{[B(\boldsymbol{x})]^2}{4(y + c)}` for positive convex `A` and non-negative convex `B`, stating that a given constant `c` and the unshifted update `y^{(t)} = \frac{B(\boldsymbol{x}^{(t)})}{2A(\boldsymbol{x}^{(t)})}` yield the optimum of the single-product problem.
- **Discrepancy**: When `c > 0` is a fixed positive constant, evaluating `F_{\mathrm{update}}(\boldsymbol{x}, y)` at `y = \frac{B(\boldsymbol{x})}{2A(\boldsymbol{x})}` gives
  $$F_{\mathrm{update}}\!\left(\boldsymbol{x}, \frac{B(\boldsymbol{x})}{2A(\boldsymbol{x})}\right) = [A(\boldsymbol{x})]^2 \left(\frac{B(\boldsymbol{x})}{2A(\boldsymbol{x})} + c\right) + \frac{[B(\boldsymbol{x})]^2}{4\left(\frac{B(\boldsymbol{x})}{2A(\boldsymbol{x})} + c\right)} = A(\boldsymbol{x})B(\boldsymbol{x}) + \frac{[A(\boldsymbol{x})]^2 c^2}{\frac{B(\boldsymbol{x})}{2A(\boldsymbol{x})} + c} > A(\boldsymbol{x})B(\boldsymbol{x}),$$
  which strictly exceeds both `A(\boldsymbol{x})B(\boldsymbol{x})` and the actual minimum `\min_{y \ge 0} F_{\mathrm{update}}(\boldsymbol{x}, y)`. Moreover, for fixed `c > 0`, the unique minimizer over `y \ge 0` is instead the truncated update `y^* = \max\!\left(\frac{B(\boldsymbol{x})}{2A(\boldsymbol{x})} - c, 0\right)`.
- **Lean verification**:
  - Counterexample: `Papers.arxiv_2312_06202.exists_simplifiedAux_gt_min_updatedSurrogate` in [`UpdatedTransform.lean`](Papers/arxiv_2312_06202/UpdatedTransform.lean) exhibits convex functions `A = 1 > 0` and `B = 2 \ge 0` on `[0, 1]` with `c = 1 > 0`, proving `A x * B x < updatedSurrogate A B x (simplifiedAux A B x) c` and `updatedSurrogate A B x (updatedAux A B c x) c < updatedSurrogate A B x (simplifiedAux A B x) c`.
  - Sharp repairs: Exact recovery holds at `c = 0` (`updatedSurrogate_simplifiedAux_zero`, when `A(x), B(x) \ne 0`), asymptotic recovery holds as `c \to 0^+` (`tendsto_updatedSurrogate_simplifiedAux`), and for fixed `c > 0` the truncated update `updatedAux A B c x` minimizes `y \mapsto F_{\mathrm{update}}(x, y)` over `y \ge 0` (`updatedSurrogate_updatedAux_le`).

### 2. Corollary 4 & Appendix B (`\label{CO4}`, `main.tex:618–634`; `\label{proofB}`, `main.tex:1277–1289`)

- **Statement in source**: The fourth compiled corollary (`\begin{corollary}` at `main.tex:618–634`, titled `Proof of Corollary 3` in Appendix B at `main.tex:1277–1289`) claims that minimizing `\sum_{k=1}^K G_k(F_{\mathrm{update},k}(\boldsymbol{x}, y_k))` over `\boldsymbol{x} \in \mathcal{X}, \boldsymbol{y} \ge 0` yields the same optimal solution as minimizing `\sum_{k=1}^K G_k(A_k(\boldsymbol{x})B_k(\boldsymbol{x}))` over `\boldsymbol{x} \in \mathcal{X}` for non-decreasing `G_k` and non-negative `B_k`, citing the `B_k(\boldsymbol{x}) = 0` relaxation in Appendix A.
- **Discrepancy**: For any fixed positive shift parameter `c_1 > 0` (under either the adaptive constant rule `c_k = c_1` on `B_k(\boldsymbol{x}) = 0` and `c_k = 0` on `B_k(\boldsymbol{x}) > 0`, or the fixed constant `c_k = c_1` everywhere), any point `\boldsymbol{x}^*` where `B_k(\boldsymbol{x}^*) = 0` has `\min_{y_k \ge 0} F_{\mathrm{update},k}(\boldsymbol{x}^*, y_k) = [A_k(\boldsymbol{x}^*)]^2 c_1 > 0 = A_k(\boldsymbol{x}^*) B_k(\boldsymbol{x}^*)`. Consequently, an original global minimizer `\boldsymbol{x}^*` on the boundary `{B_k = 0}` can be strictly dominated in the transformed problem by nearby interior points `{B_k > 0}` for every fixed `c_1 > 0`, so exact minimizer equivalence fails in the presence of boundary zeros.
- **Lean verification**:
  - Counterexample: `Papers.arxiv_2312_06202.exists_boundary_zero_not_isMinOn_updatedSurrogate` in [`UpdatedTransform.lean`](Papers/arxiv_2312_06202/UpdatedTransform.lean) constructs `X = [0, 1] \subseteq \mathbb{R}`, `A(x) = 1 + x > 0`, `B(x) = 1 - x \ge 0`, and `G(t) = t`, where `x^* = 1` is the unique global minimizer of `A(x)B(x) = 1 - x^2` with `B(x^*) = 0`. It proves that for every `c_1 > 0` and every `y^* \ge 0`, `(x^*, y^*)` is not a global minimizer of `updatedCompSurrogate` over the positive-denominator locus under the adaptive shift rule (nor over `y \ge 0` under the constant shift `c_1`).
  - Sharp repairs: Exact global-minimizer equivalence holds on the strictly positive locus `A_k(\boldsymbol{x}) > 0, B_k(\boldsymbol{x}) > 0` with `c = 0` (`exists_isMinOn_updatedCompSurrogate_iff_of_pos` for monotone `G_k`, and `isMinOn_updatedCompObj_iff_of_pos` for strictly monotone `G_k`), while on the full non-negative domain `B_k(\boldsymbol{x}) \ge 0` the adaptive composite surrogate converges pointwise to the original objective as `c_1 \to 0^+` (`tendsto_updatedCompSurrogate_adaptive`) and descends monotonically along Algorithm 2 (`updatedCompSurrogate_algoSeq_antitone`).

### 3. Appendix D Surrogate Expressions (`\label{th5}`, `main.tex:1368–1413`)

- **Statement in source**: Theorem 5 (`\label{theorem5}`, `main.tex:1011–1029`) and Appendix D (`\label{th5}`, `main.tex:1363–1416`) construct a convex upper-bounding surrogate `\widetilde{Q}_n = \widetilde{O}_n + \widetilde{S}_n + \widetilde{U}_n + \widetilde{V}_n` for `Q_n = O_n + S_n + U_n + V_n` (`main.tex:1000–1009`) by nested application of `F_{\mathrm{update}}`.
- **Discrepancy**: In the printed formulas of Appendix D:
  1. `\widetilde{O}_n` (`main.tex:1368`) places the CPU-cycles-per-bit factor `c_n` inside the second denominator/numerator term `x_{n,m}^2 c_n / (4(\alpha_{n,m}^{(k)} + b_{n,m}^{(k)}))` (and inside `\alpha_{n,m}^{(k)}` at `main.tex:1375`) rather than multiplying the outer surrogate for `c_n x_{n,m} (d_n - d_{n,m}) (\frac{w_1}{f_n^l} + w_2 k^l (f_n^l)^2)` by `c_n`.
  2. `\widetilde{S}_n` (`main.tex:1381–1392`) omits the base-station association-count factor `\sum_{j=1}^N x_{j,m}` present in `S_n` (`main.tex:1003`), decoupling `x_{n,m} \widehat{S}_{n,m}` instead of `x_{n,m} (\sum_{j=1}^N x_{j,m}) \widehat{S}_{n,m}` (whose remaining bilinear product `x_{n,m}(\sum_{j=1}^N x_{j,m})` requires an additional surrogate `\widehat{X}_{n,m}`).
  3. `\widetilde{U}_n` (`main.tex:1397`, `main.tex:1406`) omits `c_n` altogether, and `\eta_n^{(k)}` (`main.tex:1412`) writes `x_n^{(k)}` rather than `x_{n,1}^{(k)}`.
  Because of these omissions, the printed surrogate `assocSurrogatePrinted` can strictly under-approximate `Q_n` on feasible network allocations.
- **Lean verification**:
  - Counterexample: `Papers.arxiv_2312_06202.exists_assocSurrogatePrinted_lt_assocCoupledObj` in [`UserAssociationSurrogate.lean`](Papers/arxiv_2312_06202/UserAssociationSurrogate.lean) constructs an explicit 2-user feasible heterogeneous edge network (`IsFeasibleAssociation`) with all physical parameters positive (`1 < c_n`), non-negative auxiliary/shift parameters satisfying positive surrogate denominators, and auxiliaries matching the printed Appendix D formulas, and proves `assocSurrogatePrinted net aux sh q 0 < assocCoupledObj net q 0`.
  - Sharp repair: `assocSurrogateExact` in [`UserAssociationSurrogate.lean`](Papers/arxiv_2312_06202/UserAssociationSurrogate.lean) multiplies both the `\widetilde{O}_n` and `\widetilde{U}_n` surrogates by `c_n` and decouples `x_{n,m} (\sum_j x_{j,m})` via `assocHatX` (with auxiliary `\kappa_{n,m}` and shift `b_{X,n,m}`). It is jointly convex (`convexOn_assocSurrogateExact`), globally majorizes `Q_n` (`assocCoupledObj_le_assocSurrogateExact`), recovers `Q_n` exactly on the positive interior (`assocSurrogateExact_eq_assocCoupledObj_of_pos`), and descends monotonically along both Algorithm 6 (`assocSubproblemObj_intraSeq_antitone`) and Algorithm 5 (`penalizedCoupledObj_interSeq_antitone`).
