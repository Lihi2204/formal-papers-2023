# Information Structures in AC/DC Grids (`arXiv:2307.09922`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of the mathematical definitions, structural theorems, and control-architecture examples in Josh A. Taylor, *Information Structures in AC/DC Grids* (`arXiv:2307.09922`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record minor algebraic discrepancies encountered in `ACDCPSCC.tex` (`arXiv:2307.09922`) during formalization and how they are resolved in the Lean development.

### 1. $\beta$-Substitution Formula in the Balanced $\mathrm{dq}$-Frame Model (Section 5.1.1)

- **Source location**: `ACDCPSCC.tex`, Section 5.1.1, equations (7) and (8).
- **Note**: Equation (7) defines the transformed control inputs as
  $$\beta_{ij}^{\mathrm{d}} = 2\frac{m_{ij}^{\mathrm{d}} - \omega L_{ij} i_{ij}^{\mathrm{q}}}{v_j^{\mathrm{D}}}, \qquad \beta_{ij}^{\mathrm{q}} = 2\frac{m_{ij}^{\mathrm{q}} - \omega L_{ij} i_{ij}^{\mathrm{d}}}{v_j^{\mathrm{D}}}.$$
  Substituting this expression into the $\mathrm{dq}$-frame converter current equations (5),
  $$L_{ij}\dot{i}_{ij}^{\mathrm{d}} = v_i^{\mathrm{d}} + \omega L_{ij} i_{ij}^{\mathrm{q}} - R_{ij} i_{ij}^{\mathrm{d}} - \frac{1}{2} v_j^{\mathrm{D}} m_{ij}^{\mathrm{d}},$$
  does not cancel the DC capacitor voltage $v_j^{\mathrm{D}}$ and does not reproduce equation (8):
  $$L_{ij}\dot{i}_{ij}^{\mathrm{d}} = v_i^{\mathrm{d}} - R_{ij} i_{ij}^{\mathrm{d}} - \beta_{ij}^{\mathrm{d}}, \qquad L_{ij}\dot{i}_{ij}^{\mathrm{q}} = v_i^{\mathrm{q}} - R_{ij} i_{ij}^{\mathrm{q}} - \beta_{ij}^{\mathrm{q}}.$$
- **Counterexample (`DQFrameModel.lean`)**: `Papers.arxiv_2307_09922.paperBetaSub_counterexample` proves that at $L_{ij} = R_{ij} = C_{ij} = \omega = 1$, $v_i^{\mathrm{d}} = v_i^{\mathrm{q}} = i_{ij} = 0$, $i_{ij}^{\mathrm{d}} = i_{ij}^{\mathrm{q}} = 0$, $v_j^{\mathrm{D}} = 4$, and $m_{ij}^{\mathrm{d}} = 4, m_{ij}^{\mathrm{q}} = 0$, the original dynamics yield $\dot{i}_{ij}^{\mathrm{d}} = -8$ whereas (8) evaluated at (7) yields $-2$.
- **Resolution (`DQFrameModel.lean`)**: Solving (5) directly for the decoupled input $\beta_{ij}$ gives
  $$\beta_{ij}^{\mathrm{d}} = \frac{1}{2} v_j^{\mathrm{D}} m_{ij}^{\mathrm{d}} - \omega L_{ij} i_{ij}^{\mathrm{q}}, \qquad \beta_{ij}^{\mathrm{q}} = \frac{1}{2} v_j^{\mathrm{D}} m_{ij}^{\mathrm{q}} - \omega L_{ij} i_{ij}^{\mathrm{d}},$$
  with inverse modulation $m_{ij}^{\mathrm{d}} = 2(\beta_{ij}^{\mathrm{d}} + \omega L_{ij} i_{ij}^{\mathrm{q}})/v_j^{\mathrm{D}}$ and $m_{ij}^{\mathrm{q}} = 2(\beta_{ij}^{\mathrm{q}} + \omega L_{ij} i_{ij}^{\mathrm{d}})/v_j^{\mathrm{D}}$ for $v_j^{\mathrm{D}} \neq 0$ (`repairedBetaSub`, `repairedBetaModulation`). Theorem `repairedBetaSub_eq_dynnonlinACbeta` proves that substituting `repairedBetaModulation` into (5) recovers (8) identically, and `repairedBetaSub_oneWay_acToDc` confirms the resulting one-way partition $ij \in \mathcal{C}$.

## Source & Attribution

- **Title**: *Information Structures in AC/DC Grids*
- **Author(s)**: Josh A. Taylor
- **Copyright**: Copyright © 2023 Josh A. Taylor (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2307.09922 (`arXiv:2307.09922v1`); arXiv math.OC (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Structure

All mathematical results in `ACDCPSCC.tex` (Sections 2–7) are formalized under standard Lean axioms without `sorry`. (The numerical time-domain ODE integration and Matplotlib trajectories in Section 7.3 / Figure 5 are computational plots outside the theorem inventory.)

- [`PosetCausality.lean`](Papers/arxiv_2307_09922/PosetCausality.lean) — Section 2 (*Poset-causality*): upstream cones `Set.Iic`, incidence algebras, graph-poset correspondence (Results 1–2), nonlinear poset-causality (`IsNonlinearPosetCausal`), block incidence algebras (`InBlockIncidenceAlgebra`), LTI transfer-matrix poset-causality (Result 3), closed-loop transfer equivalence, and hierarchical (`IsDirectedTree`, `IsHierarchicalPoset`), coordinated (`IsCoordinatedPoset`), and leader-follower (`IsLeaderFollowerPoset`) specializations.
- [`NetworkModel.lean`](Papers/arxiv_2307_09922/NetworkModel.lean) — Sections 3, 4 & 6 (*Network modeling*, *Linear model*, *Information structures*): AC/DC grid graph structure (`ACDCGridNetwork`), connected subgrid bipartite coupling graph, universal existence of consistent acyclic converter orientations, path reachability, one-way and full state partitions (Definitions 1–2), linear AC/DC swing/circuit dynamics, poset-causality of the linear model (Lemma 1), and coordinated / leader-follower specializations (Corollaries 1–2).
- [`DQFrameModel.lean`](Papers/arxiv_2307_09922/DQFrameModel.lean) — Sections 5 & 6 (*Nonlinear $\mathrm{dq}$-frame model*): balanced `dq`-frame VSC equations, active/reactive power balance, non-partitioning of the uncompensated model, input substitutions ($\beta$-substitution including the algebraic repair documented in `## Formalization Notes`, and $\rho$-substitution), constant-voltage, combined, and timescale-separated partitions, local feedback loop orientations, Figure 1 state-coupling digraph, and nonlinear `dq`-frame network poset-causality.
- [`ExamplesAndControl.lean`](Papers/arxiv_2307_09922/ExamplesAndControl.lean) — Section 5.5 (Example 1, Figure 2), Section 6 (Figure 3), and Section 7 (Figure 4): 4-orientation classification and reactive-power feedback analysis for a point-to-point DC link, acyclic orientation verification and exact count $|\mathcal{X}(-1)| = 392$ for the 8-subgrid / 9-VSC network, and the stylized 6-AC-subgrid / 8-VSC / 11-DC-line test system with two-stage leader-follower decentralized feedback.
