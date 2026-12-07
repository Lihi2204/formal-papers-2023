# Synthesis of Constrained Robust Feedback Policies and Model Predictive Control

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Dennis Gramlich, Carsten W. Scherer, Hannah Häring, and Christian Ebenbauer, *Synthesis of constrained robust feedback policies and model predictive control* (`arXiv:2310.11404v2`, `math.OC`, 2023).

## Formalization Notes

The notes below record the discrepancies observed in the compiled LaTeX source (`main.tex`) of Dennis Gramlich, Carsten W. Scherer, Hannah Häring, and Christian Ebenbauer, *Synthesis of constrained robust feedback policies and model predictive control* (`arXiv:2310.11404v2`, `math.OC`, 2023), together with compiling Lean counterexamples in [`Papers/arxiv_2310_11404/ErrataWitnesses.lean`](Papers/arxiv_2310_11404/ErrataWitnesses.lean) and the amended formulations used in the formalization.

---

### 1. Block-row permutation in the right outer factor of Eq. (15)

- **Source location**: `arXiv:2310.11404v2`, `main.tex`, Proposition 3.1 (`prop:PreliminaryRobustInequaities`), Eq. (15) (lines 536–556).
- **Note**: In Eq. (15), the middle block-diagonal matrix (`main.tex:538-546`) orders the inner coordinates as `((1, x), w, (1, x^+), y, z)`:
  $$\operatorname{diag}\!\left(-P_k,\; M_k^{22},\; P_{k+1},\; I,\; M_k^{11}\right)$$
  (with off-diagonal multiplier blocks `M_k^{21}, M_k^{12}` coupling the `w` and `z` blocks), whereas the right outer factor (`main.tex:547-555`) places the closed-loop transition rows `(f_k^K, A_k^K, B_k^2; g_k^{1K}, C_k^{1K}, D_k^{12}; g_k^{3K}, C_k^{3K}, D_k^{32})` in block rows 2–4 and the identity selectors `(1, 0, 0; 0, I, 0; 0, 0, I)` in block rows 5–7 instead of placing `(1, 0, 0; 0, I, 0; 0, 0, I)` in block rows 2–4 and the closed-loop rows in block rows 5–7.
- **Consequence**: Multiplying `(1, x^\top, w^\top)` against the printed outer factor pairs `(x^+, y, z)` with `(-P_k^{22}, M_k^{22}, p_{k+1}^{11})` and `(1, x, w)` with `(P_{k+1}^{22}, I, M_k^{11})`, breaking the equivalence between Eq. (15) and Eq. (14) (`main.tex:518-526`).
- **Lean counterexample**: [`erratum1_counterexample`](Papers/arxiv_2310_11404/ErrataWitnesses.lean) constructs a 1-state, 1-input, 1-disturbance, 1-performance-output zero system (`erratum1Step`) and multiplier `M_k = \operatorname{diag}(1, -1)` (`erratum1Multiplier`). At `P_k = \operatorname{diag}(2, 1)`, `P_{k+1} = I_2`, `K = 0`, the true dissipation inequality [`robustCostLMI`](Papers/arxiv_2310_11404/RobustFiniteHorizon.lean) holds (`-1 - x^2 - w^2 \le 0`), whereas the printed matrix inequality [`misprintedRobustCostMatrix`](Papers/arxiv_2310_11404/ErrataWitnesses.lean) `≤ 0` fails (its quadratic form evaluates to `3 > 0` at `x = 0, w = ![2]`).
- **Formalized statement**: [`robustCostInequalityMatrix`](Papers/arxiv_2310_11404/RobustFiniteHorizon.lean) uses the aligned outer shear `rightShear (robustClShearMap step K)` matching the `((1, x), w, (1, x^+), y, z)` middle block ordering, restoring exact equivalence in [`robustCostLMI_iff_relaxedRobustCostBound`](Papers/arxiv_2310_11404/RobustFiniteHorizon.lean) and [`prop_preliminary_robust_inequalities`](Papers/arxiv_2310_11404/RobustFiniteHorizon.lean).

---

### 2. Sign of `(B_k^2, D_k^{12}, D_k^{32})` in `\widetilde{Q}_k` (Theorem 3.2)

- **Source location**: `arXiv:2310.11404v2`, `main.tex`, Theorem 3.2 (`thm:RobustPeakGainControllerSynthesis`), definition of `\widetilde{Q}_k` (lines 611–626; proof lines 664–669).
- **Note**: In the left outer matrix factor defining `\widetilde{Q}_k`, the disturbance feedthrough blocks `(B_k^2, D_k^{12}, D_k^{32})` are printed with `+` signs (`main.tex:613-615`) rather than `-` signs:
  $$\begin{pmatrix} 0 & 1 & 0 & 0 & 0 \\ -B_k^2 & 0 & I & 0 & 0 \\ -D_k^{12} & 0 & 0 & I & 0 \\ -D_k^{32} & 0 & 0 & 0 & I \end{pmatrix}$$
  (compare the dualization factor `L = [-E, I]` in the proof of Theorem 3.2 at `main.tex:664-669`, where the `(1,5)` entry is likewise printed as `+1` rather than `-1`, and Lemma 4 of Iwasaki–Hara 1998).
- **Consequence**: With `+B_k^2`, the cross-coupling between `w` and `x` in Eq. (17) has the opposite sign from Eq. (15), so Eq. (17) is not equivalent to Eq. (15).
- **Lean counterexample**: [`erratum2_counterexample`](Papers/arxiv_2310_11404/ErrataWitnesses.lean) constructs a 1-state system (`erratum2StepCross` with `A = !![-1/2]`, `B^2 = !![1]`, `C^3 = !![1]`, and all other matrices zero), `\widetilde{P} = I_2`, `\widetilde{K} = 0`, and non-diagonal multiplier `M_k = \begin{pmatrix} 1/4 & 1 \\ 1 & -4 \end{pmatrix}` (`erratum2Multiplier`). For this system, [`robustCostLMI`](Papers/arxiv_2310_11404/RobustFiniteHorizon.lean) holds (`-3(w - x/6)^2 - \frac{5}{12} x^2 \le 0`), whereas the printed LMI `0 ≤` [`misprintedRobustLinearCostMatrix`](Papers/arxiv_2310_11404/ErrataWitnesses.lean) fails (its quadratic form evaluates to `-1/8 < 0` at `(((0, 1), (0, -1)), (0, 2))`).
- **Formalized statement**: [`tildeQ`](Papers/arxiv_2310_11404/RobustFiniteHorizon.lean) uses `(-step.B2, -step.D12, -step.D32)`, establishing the exact equivalence in [`thm_robust_peak_gain_controller_synthesis`](Papers/arxiv_2310_11404/RobustFiniteHorizon.lean).

---

### 3. Scaling of the `(4,4)` block and channel-3 superscripts in Theorem 4.2

- **Source location**: `arXiv:2310.11404v2`, `main.tex`, Theorem 4.2 (`thm:infiniteRobustPeakGainControllerSynthesis`), definition of `\widetilde{Q}_N` (lines 786–793, specifically line 790; see also lines 702, 734, 784, 800, 806, 820 where the uncertainty channel `z` is printed with superscript `2` instead of `3` and line 734 omits `+` before `(C_N^3 + D_N^{31} K_N) x`).
- **Note**: In the inner block-diagonal matrix defining `\widetilde{Q}_N` at line 790, the `(4,4)` entry (corresponding to the performance output `y`) is printed as `\tilde{\nu} I` instead of `I`, whereas Eq. (22) at line 751 and Theorem 3.2 at line 621 both use `I` (because `y^\top y` in Eq. (20) at line 722 is not scaled by `\nu`).
- **Consequence**: Whenever `\tilde{\nu} \neq 1`, replacing `I` by `\tilde{\nu} I` alters the quadratic cost term from `y^\top y` to `\tilde{\nu}^{-1} y^\top y`, breaking the equivalence between Eq. (22) and Eq. (23).
- **Lean counterexample**: [`erratum3_counterexample`](Papers/arxiv_2310_11404/ErrataWitnesses.lean) constructs a 1-state stationary system (`erratum3Step` with `C^1 = !![1]` and all other matrices zero), `\widetilde{P} = I_2`, `\widetilde{K} = 0`, `M_k = \operatorname{diag}(1, -1)`, and `\tilde{\nu} = 1/2`. Here [`robustCostLMI`](Papers/arxiv_2310_11404/RobustFiniteHorizon.lean) holds (`-w^2 ≤ 0`), whereas [`misprintedInfiniteLinearCostMatrix`](Papers/arxiv_2310_11404/ErrataWitnesses.lean) fails positive semidefiniteness (evaluating to `1/2 - 1 - 1 + 1 = -1/2 < 0` on `((0, 0), (1, 0), (0, 0), (0, -1))`).
- **Formalized statement**: [`thm_infinite_robust_peak_gain_controller_synthesis`](Papers/arxiv_2310_11404/InfiniteHorizonAndMPC.lean) uses `tildeQ` with `I` in the `(4,4)` block and channel-3 matrices `(g_N^3, C_N^3, D_N^{31}, D_N^{32})`, proving exact equivalence for all `\tilde{\nu} > 0`.

---

### 4. Appendix A strict-slack and notation adjustments

- **Source location**: `arXiv:2310.11404v2`, `main.tex`, Appendix A (lines 1131, 1164).
- **Note**: At `main.tex:1131`, setting `\varepsilon = 1 - \max_{k,i} v_{ki}^\top v_{ki}` and `\tilde{\nu}^{-1} = (1 - \varepsilon)^{-1} c_N` divides by zero when `v_{ki} = 0` for all `k, i` (or when `N = 0` or `s = 0`). At `main.tex:1164`, `\widetilde{K}_k(\alpha)\alpha` is a typographical slip for `\widetilde{K}_k(\alpha)`.
- **Formalized statement**: [`thm_lossless_case`](Papers/arxiv_2310_11404/NominalLosslessAndAsymptotics.lean) chooses a strict slack `\varepsilon \in (0, 1)` with `v_{ki}^\top v_{ki} \le 1 - \varepsilon`, sets `\tilde{\nu}^{-1} = c_0 + 1` (or `c_0 + \delta_0` in Appendix B), and uses `\widetilde{K}_k(\alpha) = \alpha \widehat{\widetilde{K}}_k + (1 - \alpha)\widetilde{K}_k`.

---

### 5. Sign convention in Eq. (12) (Section 3)

- **Source location**: `arXiv:2310.11404v2`, `main.tex`, Section 3 (line 479 vs. lines 437–448 and 578–582).
- **Note**: Line 447 defines admissible disturbances by `(z_k; w_k)^\top M_k (z_k; w_k) \ge 0` (and line 582 explicitly uses positivity of these terms in the proof of Proposition 3.1), whereas Eq. (12) at line 479 prints `\le 0`. [`IsAdmissibleDisturbance`](Papers/arxiv_2310_11404/RobustFiniteHorizon.lean) follows the `\ge 0` convention of lines 447 and 582.

## Source & Attribution

- **Title**: *Synthesis of constrained robust feedback policies and model predictive control*
- **Author(s)**: Dennis Gramlich, Carsten W. Scherer, Hannah Häring, Christian Ebenbauer
- **Copyright**: Copyright © 2023 Dennis Gramlich, Carsten W. Scherer, Hannah Häring, Christian Ebenbauer (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2310.11404 (`arXiv:2310.11404v2`); arXiv math.OC (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, lemmas, propositions, theorems, and corollaries across Sections 2–6 and Appendices A–C of `arXiv:2310.11404v2` are formalized in Lean 4 inside `namespace Papers.arxiv_2310_11404`.

## Section-to-Module Mapping

| Paper Section / Result | Lean Module | Key Declarations |
|---|---|---|
| Matrix dualization & Schur complement (Iwasaki–Hara 1998, Lemma 4) | [`MatrixSchurDualization.lean`](Papers/arxiv_2310_11404/MatrixSchurDualization.lean) | `augVec`, `quadForm`, `sigmaZero`, `sqrtSigmaZero`, `posDef_inv_le_inv_iff`, `dualization_block_shear` |
| Section 2: Finite-horizon nominal DP, Proposition 2.1, Theorem 2.3 (`thm:PeakGainControllerSynthesis`) | [`NominalFiniteHorizon.lean`](Papers/arxiv_2310_11404/NominalFiniteHorizon.lean) | `NominalStepData`, `nominalCost`, `IsNominalFeasible`, `prop_preliminary_inequalities`, `thm_peak_gain_controller_synthesis` |
| Appendix A: Lossless relaxation, Theorem 2.4 (`thm:losslessCase`) | [`NominalLosslessAndAsymptotics.lean`](Papers/arxiv_2310_11404/NominalLosslessAndAsymptotics.lean) | `IsRelaxedNominalStrictlyFeasible`, `thm_lossless_case` |
| Appendix B: Asymptotic value shift as `P_f \to \infty` | [`NominalOptimalCostAsymptotics.lean`](Papers/arxiv_2310_11404/NominalOptimalCostAsymptotics.lean) | `terminalShiftMat`, `nominalCost_add_terminalShift`, `asymptotic_optimal_value_shift`, `asymptotic_optimal_value_shift_of_feasible`, `nominalOptimalCost`, `shiftedSDPOptimalCost`, `tendsto_shiftedSDPOptimalCost` |
| Section 3: Finite-horizon robust DP with LFT uncertainty, Proposition 3.1, Theorem 3.2 (`thm:RobustPeakGainControllerSynthesis`) | [`RobustFiniteHorizon.lean`](Papers/arxiv_2310_11404/RobustFiniteHorizon.lean) | `UncertainStepData`, `IsAdmissibleDisturbance`, `robustCostLMI_iff_relaxedRobustCostBound`, `prop_preliminary_robust_inequalities`, `IsMultiplierBlock`, `thm_robust_peak_gain_controller_synthesis` |
| Section 4: Infinite-horizon robust DP, Proposition 4.1, Theorem 4.2 (`thm:infiniteRobustPeakGainControllerSynthesis`) & Section 5 / Appendix C: Receding-horizon MPC, Theorem 5.1 (`thm:MPC`) | [`InfiniteHorizonAndMPC.lean`](Papers/arxiv_2310_11404/InfiniteHorizonAndMPC.lean) | `IsStationarySystem`, `extendTail`, `prop_infinite_horizon_robust_inequalities`, `thm_infinite_robust_peak_gain_controller_synthesis`, `RelaxedInfiniteDPSol`, `mpc_step_warm_start`, `thm_mpc_recursive_feasibility_and_convergence`, `exists_mpc_closed_loop_trajectory`, `mpc_state_input_tendsto_zero` |
| Formalization notes counterexamples | [`ErrataWitnesses.lean`](Papers/arxiv_2310_11404/ErrataWitnesses.lean) | `erratum1_counterexample`, `erratum2_counterexample`, `erratum3_counterexample` |
| Section 6: 2-state uncertain LFT benchmark & non-degenerate MPC stability witness | [`NumericalLFTExample.lean`](Papers/arxiv_2310_11404/NumericalLFTExample.lean) | `lftExampleStep`, `lftExample_step_eq`, `lftMultiplierCone`, `lftExample_disturbance_admissible`, `lftExample_feasible_for_all_horizons`, `lftExample_mpc_stability` |
