# Sum-Rate Maximization in Active RIS-Assisted Multi-Antenna WPCN (`arXiv:2301.01915v1`)

Lean 4 formalization of the mathematical model, convex/semidefinite/successive-convex-approximation reformulations, closed-form beamforming and phase-shift optimality propositions, and alternating optimization convergence analysis from:

> Jie Jiang, Bin Lyu, Pengcheng Chen, and Zhen Yang,  
> *Sum-Rate Maximization in Active RIS-Assisted Multi-Antenna WPCN*,  
> `arXiv:2301.01915v1` (`https://arxiv.org/abs/2301.01915`).

All formalized theorems and counterexamples are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record statement discrepancies and necessary hypothesis refinements identified while formalizing the compiled source (`final_main.tex`, `arXiv:2301.01915v1`).

### 1. Spectral-Gap Hypothesis in Proposition 1 (Section IV.B & Appendix A)

- **Compiled source**: Proposition 1 (`final_main.tex`, lines 249–252) states unconditionally that *"The optimal transmit beamforming matrix obtained by solving the relaxed version of **P2-1**, denoted by $\bm{W}_0^*$, is rank-one."* In Appendix A (lines 590–596), the proof derives the KKT stationarity equation
  $$\left(\xi^* \bm{I}_M - \sum_{k=1}^K \lambda_k^* \beta \bm{H}_k\right) \bm{W}_0^* = \bm{0}$$
  (written with $\bm{H}_{d,k}$ for $\bm{H}_k$ in lines 580–595) and invokes $\operatorname{rank}\!\left(\xi^* \bm{I}_M - \sum_{k=1}^K \lambda_k^* \beta \bm{H}_k\right) \ge M - 1$ (i.e., a simple top eigenvalue of $\sum_k \lambda_k^* \beta \bm{H}_k$) together with $\bm{W}_0^* \ne \bm{0}$.
- **Note**: Without the spectral-gap hypothesis $\operatorname{rank}\!\left(\xi^* \bm{I}_M - \sum_{k=1}^K \lambda_k^* \beta \bm{H}_k\right) \ge M - 1$ (and $\bm{W}_0^* \ne \bm{0}$), the fixed-$\bm{\tau}$ slice of relaxed **P2-1** (matching Algorithm 4 step 4, where $\bm{\tau}$ is held fixed rather than optimized jointly over $(\bm{W}_0, \bm{\tau}, \bm{e})$ in Eqs. (23)–(26)) can admit a unique global maximizer of rank strictly greater than $1$.
- **Counterexample (`unconditional_rankOne_counterexample` in `TransmitBeamforming.lean`)**: Take $M = 2$, $N = 1$, $L = 1$, $K = 6$, $P_0 = 1$, $P_r = 10$, $\beta = 1$, $\sigma_v^2 = 0$, $\sigma_r^2 = 1$, fixed $\tau_0 = \tau_k = 1/7$, $\bm{H}_r = \bm{0}$, $\bm{G}_r = \bm{0}$, $\bm{g}_{d,k} = 1$, and downlink direct channels $\bm{h}_{d,1},\dots,\bm{h}_{d,6} \in \mathbb{C}^2$ spanning the three mutually unbiased bases $\{(1,0)^T, (0,1)^T, (1,1)^T, (1,-1)^T, (1,i)^T, (1,-i)^T\}$. With $\bm{\tau}$ held fixed at $\tau_k = 1/7$, the isotropic rank-$2$ matrix $\bm{W}_0^* = \frac{1}{2}\bm{I}_2$ is feasible for relaxed **P2-1** with $\operatorname{rank}(\bm{W}_0^*) = 2$ and achieves objective $\frac{1}{7}\log 36$, whereas every feasible matrix $\bm{W}_0$ with $\operatorname{rank}(\bm{W}_0) \le 1$ has objective at most $\frac{1}{7}\log 32 < \frac{1}{7}\log 36$. (By contrast, when optimizing jointly over $(\bm{W}_0, \bm{\tau}, \bm{e})$ in relaxed **P2-1** (Eqs. (23)–(26)), the rank-$1$ matrix $\bm{W}_0 = \operatorname{diag}(1, 0)$ with $\bm{\tau} = (6/35, 0, 6/35, 6/35, 6/35, 6/35)$ achieves $\frac{6}{7}\log(11/6) > \frac{1}{7}\log 36$.)
- **Formalized statement**: `rankOne_of_kkt_simple_top_eig` in [`TransmitBeamforming.lean`](Papers/arxiv_2301_01915/TransmitBeamforming.lean) proves $\operatorname{rank}(\bm{W}_0^*) = 1$ under `RelaxedP21KKTStationary`, $\bm{W}_0^* \ne \bm{0}$, and $\operatorname{rank}(A) \ge M - 1$.

### 2. Lifted WET RIS Amplification Power Formula (Eq. (27), Section IV.C)

- **Compiled source**: Equation (27) (`final_main.tex`, lines 269 and 283–287) rewrites the WET active-RIS amplification power constraint Eq. (7) ($P_0 \|\bm{\Phi}_0 \bm{H}_r\|_F^2 + \sigma_v^2 \|\bm{\Phi}_0 \bm{I}_N\|_F^2 \le P_r$) in terms of $\bm{\Psi}_0 = \tilde{\bm{\varphi}}_0 \tilde{\bm{\varphi}}_0^H$ as
  $$P_0 \operatorname{Tr}(\tilde{\bm{H}}_r \bm{\Psi}_0) + \sigma_v^2 \operatorname{Tr}(\bm{\Psi}_0) \le P_r, \qquad \tilde{\bm{H}}_r = \begin{bmatrix} \bm{H}_r \bm{H}_r^H & \bm{0} \\ \bm{0} & \bm{0} \end{bmatrix}.$$
- **Note**:
  1. Because $\bm{\Phi}_0 = \operatorname{diag}(\phi_{0,1},\dots,\phi_{0,N})$ is diagonal, $\|\bm{\Phi}_0 \bm{H}_r\|_F^2 = \sum_{n=1}^N |\phi_{0,n}|^2 (\bm{H}_r \bm{H}_r^H)_{n,n}$ depends only on the diagonal of $\bm{H}_r \bm{H}_r^H$. Retaining the off-diagonal entries of $\bm{H}_r \bm{H}_r^H$ in $\tilde{\bm{H}}_r$ introduces cross-terms $\overline{\phi_{0,n}} (\bm{H}_r \bm{H}_r^H)_{n,m} \phi_{0,m}$ ($n \ne m$) into $\operatorname{Tr}(\tilde{\bm{H}}_r \bm{\Psi}_0)$.
  2. Since $[\bm{\Psi}_0]_{N+1,N+1} = 1$, $\operatorname{Tr}(\bm{\Psi}_0) = \|\bm{\Phi}_0 \bm{I}_N\|_F^2 + 1$ rather than $\|\bm{\Phi}_0 \bm{I}_N\|_F^2$, shifting the thermal-noise term by $+\sigma_v^2$.
- **Counterexample (`wetRisAmpPower_lifted_offDiag_counterexample` in `TransmitBeamforming.lean`)**: For $N = 2$, $M = 1$, $\bm{H}_r = [1, 1]^T$, $a_{0,1} = a_{0,2} = 1$, and $\theta_{0,1} = 0, \theta_{0,2} = \pi$, we have $\operatorname{Re}(\operatorname{Tr}(\tilde{\bm{H}}_r \bm{\Psi}_0)) = 0$ whereas $\|\bm{\Phi}_0 \bm{H}_r\|_F^2 = 2$.
- **Formalized statement**: `frobNormSq_risMatWET_mul_eq_trace_diag` and `wetRisAmpPower_eq_trace_lifted` in [`TransmitBeamforming.lean`](Papers/arxiv_2301_01915/TransmitBeamforming.lean) establish the exact identity using the diagonalized lifted matrix $\operatorname{diag}((\bm{H}_r \bm{H}_r^H)_{1,1},\dots,(\bm{H}_r \bm{H}_r^H)_{N,N}, 0)$ and $\operatorname{Tr}(\bm{\Psi}_0) - 1$.

### 3. Principal-Branch `[0, 2π)` Wrapping in Proposition 2 (Section IV.D & Appendix B)

- **Compiled source**: Constraint (9) (`final_main.tex`, line 146) requires $0 \le \theta_{k,n} \le 2\pi$, while Proposition 2 (lines 363–364) writes
  $$\theta_{k,n}^* = \arg(g_{d,k}) - \arg(\bm{g}_{u,k,n}) + \arg(\bm{g}_{r,k,n}).$$
- **Note**: With principal-branch arguments $\arg(\cdot) \in (-\pi, \pi]$, the unreduced combination $\arg(g_{d,k}) - \arg(\bm{g}_{u,k,n}) + \arg(\bm{g}_{r,k,n})$ takes values in $(-3\pi, 3\pi]$ and can fall outside $[0, 2\pi]$. Reducing modulo $2\pi$ into $[0, 2\pi)$ preserves $e^{j \theta_{k,n}^*}$ and satisfies Eq. (9).
- **Formalized statement**: `optimalRisPhase` in [`RisReflectionAndConvergence.lean`](Papers/arxiv_2301_01915/RisReflectionAndConvergence.lean) wraps `optimalRisPhaseRaw` modulo $2\pi$ into $[0, 2\pi)$ (`optimalRisPhase_mem_Ico`, `exp_optimalRisPhase_eq`), proving both global SNR optimality (`snr_optimalRisPhase_eq_ampOnlySnr`) and **(P1)** feasibility preservation (`isFeasibleP1_with_optimalRisPhase`).

## Source & Attribution

- **Title**: *Sum-Rate Maximization in Active RIS-Assisted Multi-Antenna WPCN*
- **Author(s)**: Jie Jiang, Bin Lyu, Pengcheng Chen, Zhen Yang
- **Copyright**: Copyright © 2023 Jie Jiang, Bin Lyu, Pengcheng Chen, Zhen Yang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2301.01915 (`arXiv:2301.01915v1`); arXiv cs.IT (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Module Overview

This formalization covers all analytical results in Sections II–IV and Appendices A–B of `arXiv:2301.01915v1` (Section V presents Monte Carlo simulation plots rather than mathematical statements):

- **[`Papers/arxiv_2301_01915/SystemModel.lean`](Papers/arxiv_2301_01915/SystemModel.lean)** (Sections II–III):
  - Harvest-then-transmit (HTT) active-RIS multi-antenna WPCN model (`WpcnChannelModel`, `WpcnControl`), equivalent downlink/uplink channels (`equivDownlink`, `equivUplink`), harvested DC energy (`harvestedEnergy`), active-RIS amplification power budgets (`wetRisAmpPower`, `witRisAmpPower`), uplink SNR (`snr`), user rate (`userRate`), and sum-rate (`sumRate`).
  - Joint non-convex optimization problem **(P1)** (`IsFeasibleP1`) and a concrete `2 × 2 × 2 × 2` active-RIS (`a_max > 1`) non-vacuity witness (`exists_nontrivial_feasibleP1`).
- **[`Papers/arxiv_2301_01915/ReceiveBeamforming.lean`](Papers/arxiv_2301_01915/ReceiveBeamforming.lean)** (Section IV.A, Algorithm 4 step 3):
  - Uplink noise covariance `Σ_k` (`noiseCovWIT`, `noiseCovWIT_posDef`) and linear MMSE receive beamformer `w_k^* = M_k⁻¹ g_k` (`mmseMatrix`, `mmseMatrix_posDef`, `mmseBeamformer`).
  - Sherman–Morrison proportionality to the MVDR / max-SNR filter (`mmseBeamformer_proportional_inv_noiseCov`), Hermitian positive-definite Cauchy–Schwarz SNR bound (`snr_le_max`, `snr_mmseBeamformer_eq_max`), and sum-rate monotonicity of the block update (`mmseUpdate_isFeasibleP1`, `sumRate_le_sumRate_mmseUpdate`).
- **[`Papers/arxiv_2301_01915/TransmitBeamforming.lean`](Papers/arxiv_2301_01915/TransmitBeamforming.lean)** (Sections IV.B–IV.C, Appendix A):
  - Joint concavity of the perspective rate function `τ log(1 + ε e / τ)` (`perspectiveRate_concave`) and exact reformulation of **(P2)** as rank-one **(P2-1)** (`userRate_eq_perspectiveRate`, `trace_downlinkCov_mul_outer`, `witRisAmpPower_mul_tau_eq`, `exists_beamformer_of_rank_one_posSemidef`).
  - Spectral-gap repair of Proposition 1 (`rankOne_of_kkt_simple_top_eig`) together with a compiling fixed-`τ` counterexample (`unconditional_rankOne_counterexample`) showing that rank-one tightness requires the dual spectral-gap hypothesis; see `## Formalization Notes`.
  - Lifted `(N + 1) × (N + 1)` trace identities for WET energy harvesting (`harvestedEnergy_eq_trace_lifted`) and WET RIS amplification power (`frobNormSq_risMatWET_mul_eq_trace_diag`, `wetRisAmpPower_eq_trace_lifted`), together with an off-diagonal counterexample (`wetRisAmpPower_lifted_offDiag_counterexample`); see `## Formalization Notes`.
- **[`Papers/arxiv_2301_01915/RisReflectionAndConvergence.lean`](Papers/arxiv_2301_01915/RisReflectionAndConvergence.lean)** (Sections IV.D–IV.E, Appendix B):
  - Decomposition of **(P3)** into `K` independent per-user SNR problems **(P4)** (`witNumerator_eq`, `witDenominator_phase_invariant`, `witRisAmpPower_phase_invariant`).
  - Closed-form optimal WIT phase shifts (Proposition 2, `optimalRisPhaseRaw`, `optimalRisPhase`, `snr_le_ampOnlySnr`, `snr_optimalRisPhase_eq_ampOnlySnr`, `sumRate_le_with_optimalRisPhase`), wrapping modulo `2π` into `[0, 2π)`; see `## Formalization Notes`.
  - Epigraph equivalence **(P4-1)** ↔ **(P4-2)** (`p4_1_iff_p4_2`), first-order Taylor majorization (`sqrt_mul_le_scaMajorant`), and recursive feasibility/monotonicity of the SCA subproblem **(P4-3)** (`scaFeasible_implies_ampOnlySnr_ge`, `prevIterate_isFeasibleP4Sca`).
  - Channel- and budget-dependent uniform upper bounds on harvested energy (`harvestedEnergy_le_bound`) and sum-rate (`sumRate_le_upperBound`), establishing convergence of any monotone feasible alternating optimization iterate sequence (`ao_objective_converges`).
- **[`Papers/arxiv_2301_01915.lean`](Papers/arxiv_2301_01915/)**: Umbrella module re-exporting the four formalization files.

## Building

```bash
lake build
```
