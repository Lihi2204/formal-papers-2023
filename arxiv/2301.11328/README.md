# Cell-Free ISAC MIMO Systems: Joint Sensing and Communication Beamforming

Lean 4 formalization of Umut Demirhan and Ahmed Alkhateeb, *Cell-Free ISAC MIMO Systems: Joint Sensing and Communication Beamforming* (`arXiv:2301.11328v1`).

## Formalization Notes

The notes below record two minor scalar/dimension slips in the prose discussion of Section V-B (`How Many Sensing Streams Do We Need?`) in Umut Demirhan and Ahmed Alkhateeb, *Cell-Free ISAC MIMO Systems: Joint Sensing and Communication Beamforming* (`arXiv:2301.11328v1`, `JSC_journal.tex`). Neither slip affects the validity of Propositions 1–4.

### 1. Eigenvalue Multiplier for Diagonal Blocks $\mathbf{A}_m - \nu_m^\star \mathbf{I}_{N_t}$ (Section V-B, `JSC_journal.tex`, line 419)

- **Compiled statement (`arXiv:2301.11328v1`, Section V-B)**: Following Remark 2, the text states that each diagonal block $\mathbf{A}_m - \nu_m^\star \mathbf{I}_m$ (with $\mathbf{A}_m = \bar{\zeta}_m \mathbf{a}(\theta_m)\mathbf{a}^H(\theta_m)$ and $\|\mathbf{a}(\theta_m)\|_2^2 = N_t$) has a nullspace vector $\mathbf{f}_{mq} = \mathbf{a}(\theta_m)$ if $\nu_m^\star = \bar{\zeta}_m$, and has empty nullspace if $\nu_m^\star \neq \bar{\zeta}_m$.
- **Mathematical correction**: Since $\mathbf{a}^H(\theta_m)\mathbf{a}(\theta_m) = N_t$, we have
  $$(\mathbf{A}_m - \nu_m^\star \mathbf{I}_{N_t})\mathbf{a}(\theta_m) = \bigl(\bar{\zeta}_m \|\mathbf{a}(\theta_m)\|_2^2 - \nu_m^\star\bigr)\mathbf{a}(\theta_m) = (N_t \bar{\zeta}_m - \nu_m^\star)\mathbf{a}(\theta_m).$$
  Thus, when $\bar{\zeta}_m > 0$ and $N_t > 1$, the nontrivial nullspace occurs at $\nu_m^\star = N_t \bar{\zeta}_m$ (or $\bar{\zeta}_m \|\mathbf{a}(\theta_m)\|_2^2$), whereas $\nu_m^\star = \bar{\zeta}_m$ yields an invertible block with trivial nullspace.
- **Formal verification**:
  - Counterexample (`Papers.«arxiv-2301.11328».erratum_secVB_eigenvalue_counterexample` in `Papers/arxiv-2301.11328/Instantiation.lean`): for $M_t = 2$, $N_t = 2$, $\bar{\zeta}_m = 1$, and $\mathbf{a}(\theta_0) = [1, 1]^T, \mathbf{a}(\theta_1) = [1, -1]^T$, setting $\nu_m^\star = \bar{\zeta}_m = 1$ gives $(\mathbf{A}_m - \mathbf{I}_2)\mathbf{a}(\theta_m) = \mathbf{a}(\theta_m) \neq \mathbf{0}$ and $\ker(\mathbf{A} - \sum_m \mathbf{D}_m) = \{\mathbf{0}\}$.
  - Repair (`Papers.«arxiv-2301.11328».erratum_secVB_eigenvalue_repair` in `Papers/arxiv-2301.11328/Instantiation.lean` and `Papers.«arxiv-2301.11328».proposition3_sensingStreams_le_numTxAp` in `Papers/arxiv-2301.11328/SensingStreamBounds.lean`): setting $\nu_m^\star = N_t \bar{\zeta}_m = 2$ yields $(\mathbf{A}_m - 2\mathbf{I}_2)\mathbf{a}(\theta_m) = \mathbf{0}$, and Proposition 3 holds for any $\nu_m^\star > 0$.

### 2. Minimum Rank Expression in Proof of Proposition 3 (Section V-B, `JSC_journal.tex`, line 425)

- **Compiled statement (`arXiv:2301.11328v1`, Section V-B)**: In the proof paragraph immediately following Proposition 3, the minimum rank of $\mathbf{A} - \sum_{m \in \mathcal{M}_t} \nu_m^\star \mathbf{D}_m \in \mathbb{C}^{M_t N_t \times M_t N_t}$ for $\nu_m^\star > 0$ is written as $(M_t - 1)N_t$.
- **Mathematical correction**: Because $\mathbf{A} - \sum_{m \in \mathcal{M}_t} \nu_m^\star \mathbf{D}_m$ is block-diagonal with $M_t$ blocks of size $N_t \times N_t$ and each block $\mathbf{A}_m - \nu_m^\star \mathbf{I}_{N_t}$ has rank at least $N_t - 1$ (since $\mathrm{rank}(\mathbf{A}_m) \le 1$ and $\nu_m^\star > 0$), the minimum rank is $M_t(N_t - 1)$ (giving nullity $M_t N_t - M_t(N_t - 1) = M_t$). The two expressions agree only when $M_t = N_t$.
- **Formal verification**: Proved in full generality as $M_t(N_t - 1) \le \mathrm{rank}(\mathbf{A} - \sum_m \nu_m^\star \mathbf{D}_m)$ in `Papers.«arxiv-2301.11328».proposition3_sensingStreams_le_numTxAp` (`Papers/arxiv-2301.11328/SensingStreamBounds.lean`) and instantiated with equality at $M_t = 2, N_t = 2$ in `Papers.«arxiv-2301.11328».erratum_secVB_eigenvalue_repair` (`Papers/arxiv-2301.11328/Instantiation.lean`).

### 3. Rank-$\le 1$ Relaxation in `(P3.1-SDP)` (`IsFeasibleP31Sdp`, Section VI, `JSC_journal.tex`, eq. (42e))

- **Compiled statement (`arXiv:2301.11328v1`, Section VI)**: The rank-constrained SDP `(P3.1-SDP)` includes the constraint $\mathrm{rank}(\mathbf{P}_s) = 1$ for all streams $s \in \mathcal{S}$.
- **Formalization choice**: In `Papers.«arxiv-2301.11328».IsFeasibleP31Sdp` (`Papers/arxiv-2301.11328/PowerAllocationSDP.lean`), the rank constraint is formalized as `(PMat s).rank ≤ 1` rather than `(PMat s).rank = 1`. This allows zero-power streams ($\mathbf{p}_s = \mathbf{0}$, giving $\mathbf{P}_s = \mathbf{p}_s \mathbf{p}_s^T = \mathbf{0}$ of rank $0$) to remain feasible under the forward embedding `p31b_to_p31Sdp`. Note that `PowerAllocationSDP.lean` proves the forward embeddings `p31a_to_p31b`, `p31b_to_p31a`, and `p31b_to_p31Sdp` (as well as `p31Sdr_relaxes_p31Sdp`), while the reverse factorization from `(P3.1-SDP)` back to `(P3.1b)` is not stated.

## Source & Attribution

- **Title**: *Cell-Free ISAC MIMO Systems: Joint Sensing and Communication Beamforming*
- **Author(s)**: Umut Demirhan, Ahmed Alkhateeb
- **Copyright**: Copyright © 2023 Umut Demirhan, Ahmed Alkhateeb (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2301.11328 (`arXiv:2301.11328v1`); arXiv `cs.IT` / `eess.SP` / `math.IT` (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, problem formulations, lemmas, remarks, propositions, and derivations from Sections II–VI and Appendices A–D of `arXiv:2301.11328v1` are formalized in Lean 4 under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms. Section VII (Results) presents numerical simulation curves (Figs. 2–6) and contains no formal mathematical theorems.

## Module Map

- `Papers/arxiv-2301.11328.lean`: Top-level umbrella exporting all submodules.
- `Papers/arxiv-2301.11328/SystemModel.lean`: Multi-static cell-free ISAC MIMO signal model, communication SINR (eqs. (1)–(7)), sensing SNR and SDP trace form (eqs. (8)–(14), (23), Appendices A–B).
- `Papers/arxiv-2301.11328/PrioritizedBeamforming.lean`: Communication-prioritized conjugate and nullspace sensing beams (Section III, eqs. (15)–(16)) and sensing-prioritized RZF and max-min SINR SOCP reformulation (Section IV, eqs. (17)–(20)).
- `Papers/arxiv-2301.11328/JointBeamformingSDP.lean`: Joint sensing and communication beamforming `(P2.1)`, `(P2.1-SDP)`, `(P2.1-SDR)` equivalences and Proposition 1 rank-one reconstruction (Section V, eqs. (21)–(30), Appendix C).
- `Papers/arxiv-2301.11328/SensingStreamBounds.lean`: Dual problem `(D2.1-SDR)`, Lagrangian identities, Remark 1, KKT complementary slackness, Proposition 2, Remark 2, Proposition 3, and Proposition 4 almost-sure Rayleigh stream bound (Section V-B, eqs. (31)–(39), Appendix D).
- `Papers/arxiv-2301.11328/PowerAllocationSDP.lean`: Fixed-beam power allocation `(P3.1a)`, `(P3.1b)`, `(P3.1-SDP)`, `(P3.1-SDR)` equivalences and sensing SNR preservation (Section VI, eqs. (40)–(42)).
- `Papers/arxiv-2301.11328/Instantiation.lean`: Concrete non-degenerate two-AP, two-antenna cell-free ISAC MIMO witness and verification of the Section V-B eigenvalue factor.

## Statement Fidelity Summary

| Source Item | Source Location | Lean Declaration (`Papers.«arxiv-2301.11328».*`) | Module | Hypothesis Fidelity | Conclusion Fidelity | Status |
| --- | --- | --- | --- | --- | --- | --- |
| Downlink signal & communication SINR | Sec. II-A–B, eqs. (1)–(7) | `txSignal`, `commRxSignal`, `commSinrPerAp`, `commSinr`, `commSinrPerAp_eq_commSinr` | `SystemModel.lean` | Exact (`Fintype` index sets, `Complex`) | Exact equivalence of per-AP and stacked SINR | Proved |
| Multi-static sensing SNR & SDP trace identity | Sec. II-C & V, eqs. (8)–(14), (23), App. A–B | `sensingSnr`, `sensingMatrix`, `userChannelMatrix`, `sensingSnrSdp`, `sensingSnr_eq_sensingSnrSdp`, `sensingSnr_eq_expectation_ratio` | `SystemModel.lean` | Exact (`properComplexGaussianMeasure` channel/noise) | Exact quadratic-to-trace identity and $\mathbb{E}$ ratio | Proved |
| Conjugate sensing beamforming optimality | Sec. III, eq. (15) | `conjugateSensingBeam`, `conjugateSensingBeam_optimal` | `PrioritizedBeamforming.lean` | Exact ($p_{mq} \ge 0$, $\|\mathbf{a}(\theta_m)\|_2^2 = N_t$, $\|\mathbf{w}\|_2^2 \le p_{mq}$) | Exact Cauchy–Schwarz optimality | Proved |
| Nullspace sensing beamforming optimality | Sec. III, eq. (16) | `commNullspaceProj`, `nullspaceSensingBeam`, `inner_channel_nullspaceSensingBeam_eq_zero`, `nullspaceSensingBeam_optimal` | `PrioritizedBeamforming.lean` | Exact ($p_{mq} \ge 0$, nonzero projection, $\|\mathbf{w}\|_2^2 \le p_{mq}$, $\mathbf{H}_m^H \mathbf{w} = 0$) | Exact zero UE interference & nullspace optimality | Proved |
| RZF beamforming & max-min SINR SOCP equivalence | Sec. IV, eqs. (17)–(20) | `rzfGramMatrix`, `rzfCommBeam`, `IsFeasibleP12`, `IsFeasibleP12Socp`, `feasibleP12_anti`, `feasibleP12_iff_socp` | `PrioritizedBeamforming.lean` | Exact ($\lambda > 0$, $\gamma > 0$, $\sigma_u^2 > 0$) | Exact feasibility equivalence via phase rotation | Proved |
| Joint beamforming `(P2.1)` / `(P2.1-SDP)` / `(P2.1-SDR)` | Sec. V, eqs. (21)–(27) | `IsFeasibleP21`, `IsFeasibleP21Sdp`, `IsFeasibleP21Sdr`, `sinr_ge_iff_sdpTrace`, `feasibleP21_to_p21Sdp`, `feasibleP21Sdp_to_p21`, `p21Sdr_relaxes_p21Sdp` | `JointBeamformingSDP.lean` | Exact ($\gamma_u > 0$, $\sigma_u^2 > 0$, PSD + rank constraints) | Exact objective & feasibility equivalence | Proved |
| Proposition 1 (Rank-one reconstruction) | Sec. V, eqs. (28)–(30), App. C | `reconstructedCommBeam`, `reconstructedFu`, `reconstructedFQ`, `reconstructedSensingBeam`, `proposition1_rankOne_reconstruction` | `JointBeamformingSDP.lean` | Exact (`IsFeasibleP21Sdr`, $\gamma_u > 0$, $\sigma_u^2 > 0$, optional $\mathrm{rank}(\mathbf{F}''_{\mathcal{Q}}) \le Q$) | Exact rank-1 $\mathbf{F}''_u$, preserved sensing SNR, spectral sensing beams | Proved |
| Dual `(D2.1-SDR)` & Remark 1 | Sec. V-B, eqs. (31)–(35), App. D | `dualMatrixB_u`, `dualMatrixB_Q`, `lagrangianP21Sdr_eq_compact`, `weakDuality_p21Sdr_d21Sdr`, `remark1_dualMatrix_sub` | `SensingStreamBounds.lean` | Exact ($\lambda_u \ge 0$, $\nu_m \ge 0$, $\mathbf{B}_u \preceq 0$, $\mathbf{B}_{\mathcal{Q}} \preceq 0$) | Exact compact Lagrangian, weak duality, $\mathbf{B}_u - \mathbf{B}_{\mathcal{Q}}$ identity | Proved |
| Proposition 2 (KKT nullspace conditions) | Sec. V-B, eq. (36) | `kkt_complementary_nullspace`, `proposition2_sensingMatrix_nullspace` | `SensingStreamBounds.lean` | Exact ($\gamma_u > 0$, $\lambda_u \ge 0$, $\mathbf{B}_u^\star \preceq 0$, $\mathbf{F}_{\mathcal{Q}}^\star \succeq 0$, $\mathbf{B}_{\mathcal{Q}}^\star \mathbf{F}_{\mathcal{Q}}^\star = 0$) | Exact $\mathbf{Q}_u \mathbf{F}_{\mathcal{Q}}^\star = 0$ ($\lambda_u^\star > 0$) and $(\mathbf{A} - \sum_m \nu_m^\star \mathbf{D}_m)\mathbf{F}_{\mathcal{Q}}^\star = 0$ | Proved |
| Remark 2 & Proposition 3 (Deterministic stream bound) | Sec. V-B, eqs. (37)–(38) | `remark2_sensingMatrix_blockDiagonal`, `mem_sensingBeamSubspace_of_nullspace`, `proposition3_sensingStreams_le_numTxAp` | `SensingStreamBounds.lean` | Exact ($\nu_m^\star > 0$ for all $m \in \mathcal{M}_t$) | Exact $\mathrm{rank}(\mathbf{F}_{\mathcal{Q}}^\star) \le M_t$ and $\mathrm{rank}(\mathbf{A} - \sum_m \nu_m^\star \mathbf{D}_m) \ge M_t(N_t - 1)$ | Proved |
| Proposition 4 (Almost-sure Rayleigh stream bound) | Sec. V-B, eq. (39) | `restrictedSensingSubspace`, `proposition4_rayleigh_sensingStreams_ae_le` | `SensingStreamBounds.lean` | Exact ($\mathbf{h}_u \sim \mathcal{CN}(\mathbf{0}, \mathbf{I}_{M_t N_t})$ i.i.d., $\nu_m^\star > 0$, $\lambda_u^\star > 0$) | Exact $\mathrm{rank}(\mathbf{F}_{\mathcal{Q}}^\star) \le \max(M_t - U, 0)$ almost surely | Proved |
| Fixed-beam power allocation `(P3.1a)`–`(P3.1-SDR)` | Sec. VI, eqs. (40)–(42) | `IsFeasibleP31a`, `IsFeasibleP31b`, `IsFeasibleP31Sdp`, `IsFeasibleP31Sdr`, `p31a_to_p31b`, `p31b_to_p31a`, `p31b_to_p31Sdp`, `p31Sdr_relaxes_p31Sdp`, `fixedBeamPowerAlloc_preserves_sensingSnr` | `PowerAllocationSDP.lean` | Exact ($\gamma_u > 0$, $p_{ms} \ge 0$, PSD; `rank(P_s) = 1` relaxed to `≤ 1` for zero-power streams) | Exact forward embeddings (`p31a ↔ p31b → p31Sdp`) and sensing SNR preservation | Proved |
| Non-degenerate domain instantiation & Sec. V-B check | Sec. II–VI | `exampleSystem_feasibleP21_and_sdp`, `exampleSystem_feasibleP12_and_socp`, `exampleSystem_feasibleP31a_and_sdp`, `erratum_secVB_eigenvalue_counterexample`, `erratum_secVB_eigenvalue_repair` | `Instantiation.lean` | Concrete $M_t = 2, M_r = 1, N_t = 2, U = 1, Q = 1$ system | Joint feasibility across all formulations and exact eigenvalue verification | Proved |
