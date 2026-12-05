# Time-Domain Channel Estimation for Extremely Large MIMO THz Communication Systems Under Dual-Wideband Fading Conditions

Lean 4 formalization of the mathematical channel models, spatial-wideband delay bounds, matrix factorizations, and alternating direction method of multipliers (ADMM) subproblem identities from `arXiv:2310.14745v1`, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The following minor typographical discrepancies were identified in `manuscript.tex` (`arXiv:2310.14745v1`) during formalization. Each discrepancy is accompanied by a compiling counterexample in [`Papers/arxiv_2310_14745/ErrataExamples.lean`](Papers/arxiv_2310_14745/ErrataExamples.lean) and resolved cleanly in the main formalization modules.

1. **Proposition 1 delay-indicator vector dimension and noise matrix shape (Section III-A, Proposition 1, Eq. (14); `manuscript.tex:207, 210`)**:
   - *Source statement*: Eq. (14) (`manuscript.tex:207`) writes $\mathbf{E} \triangleq \mathbf{I}_T \otimes [e_{1,1,1}, \ldots, e_{M,N,L_p}]^{\mathrm{T}} \in \{0,1\}^{MNL_pKT \times T}$ with scalar entries $e_{m,n,\ell} \in \{0,1\}$, and `manuscript.tex:210` writes $\mathbf{N} \in \mathbb{C}^{M \times N}$.
   - *Discrepancy*: A scalar-entry vector $[e_{1,1,1}, \ldots, e_{M,N,L_p}]^{\mathrm{T}}$ has $M N L_p$ entries rather than $M N L_p K$ entries whenever $K \ge 2$, and cannot distinguish $K \ge 2$ delay bins (verified for $M = N = L_t = L_p = T = 1, K = 2$ in `erratum_prop1_scalar_delay_insufficient`). As used in the proof of Proposition 1 (`manuscript.tex:219`), each entry is a $K \times 1$ indicator vector $\mathbf{e}_{m,n,\ell} \in \{0,1\}^{K \times 1}$ (and $L_t K \times 1$ across $L_t$ filter taps), and the noise matrix has shape $\mathbf{N} \in \mathbb{C}^{M \times T}$ matching $\mathbf{Y} \in \mathbb{C}^{M \times T}$ (and $\mathbf{n}(t) \in \mathbb{C}^{M \times 1}$ for $t = 1, \ldots, T$ at `manuscript.tex:256`).
   - *Formalization*: `delayMatrix` and `receivedMatrix_eq_channelMatrix_mul_phiMatrix_mul_delayMatrix` in [`SignalFactorization.lean`](Papers/arxiv_2310_14745/SignalFactorization.lean) use $K$-dimensional indicator vectors $\mathbf{e}_{m,n,i,\ell} \in \{0,1\}^K$ and $\mathbf{N} \in \mathbb{C}^{M \times T}$.

2. **Proposition 2 left factor $\mathbf{F}_1$ dictionary and Kronecker grouping (Section III-C, Proposition 2; Eq. (22) for $\mathbf{H} = \mathbf{F}_1 \mathbf{Z} \mathbf{F}_2$ and Eq. (23) for $\mathbf{F}_1$, `manuscript.tex:318, 321`)**:
   - *Source statement*: Inside Proposition 2 (where Eq. (22) states $\mathbf{H} = \mathbf{F}_1 \mathbf{Z} \mathbf{F}_2$), Eq. (23) (`manuscript.tex:321`) defines the diagonal blocks of $\mathbf{F}_1 \in \mathbb{C}^{M \times M^2 N L_p}$ as $(\mathbf{1}_{1 \times L_p N} \otimes \boldsymbol{\delta}_m^{\mathrm{T}})\mathbf{F}_{\mathrm{TX}}$.
   - *Discrepancy*: The row vector $\mathbf{1}_{1 \times L_p N} \otimes \boldsymbol{\delta}_m^{\mathrm{T}}$ has length $L_p N M$, which is incompatible with right-multiplication by $\mathbf{F}_{\mathrm{TX}} \in \mathbb{C}^{N \times N}$ when $L_p M \neq 1$, and uses the transmit dictionary $\mathbf{F}_{\mathrm{TX}}$ rather than the receive dictionary $\mathbf{F}_{\mathrm{RX}}^{\mathrm{H}}$ from Eqs. (26)–(29) (`manuscript.tex:333–339`; verified for $M = N = 2, L_p = 1$ in `erratum_prop2_tx_for_rx_mismatch`).
   - *Formalization*: `beamspaceLeftFactor` in [`SignalFactorization.lean`](Papers/arxiv_2310_14745/SignalFactorization.lean) uses $\mathbf{1}_{1 \times N L_p} \otimes (\boldsymbol{\delta}_m^{\mathrm{T}} \mathbf{F}_{\mathrm{RX}}^{\mathrm{H}})$ (`beamspaceLeftFactor_eq_submatrix_blockDiagonal`), proving $\mathbf{H} = \mathbf{F}_1 \mathbf{Z} \mathbf{F}_2$ in `channelMatrix_eq_beamspace_factorization`.

3. **ADMM $\mathbf{H}$-subproblem gradient right-factor and penalty sign (Section III-D, Eqs. (43)–(44); `manuscript.tex:424, 432, 436`)**:
   - *Source statement*: The unnumbered first-term derivative (`manuscript.tex:424`), Eq. (43) (`manuscript.tex:432`), and Eq. (44) (`manuscript.tex:436`) write the gradient of $\mathcal{L}_\rho(\mathbf{H})$ as $-2(\mathbf{Y} - \mathbf{H}\mathbf{\Phi}\mathbf{E}^{(j+1)}) + (\mathbf{C}^{(j)})^{\mathrm{H}} + \mathbf{C}^{(j)} - 2(\mathbf{H} - \mathbf{F}_1 \mathbf{Z}^{(j+1)} \mathbf{F}_2) = \mathbf{0}$.
   - *Discrepancy*: Differentiating $\Vert \mathbf{Y} - \mathbf{H}\mathbf{A} \Vert_{\mathrm{F}}^2$ with respect to $\mathbf{H}$ requires right-multiplication by $\mathbf{A}^{\mathrm{H}} = (\mathbf{\Phi}\mathbf{E}^{(j+1)})^{\mathrm{H}}$, and in the halved directional gradient matching `admmHObjective`'s normal equation the penalty term $\frac{\rho}{2}\Vert \mathbf{H} - \mathbf{R}_0 \Vert_{\mathrm{F}}^2$ has gradient $+\frac{\rho}{2}(\mathbf{H} - \mathbf{R}_0)$ rather than $-2(\mathbf{H} - \mathbf{R}_0)$ (verified on a concrete $1 \times 1$ instance in `erratum_admm_h_gradient_counterexample`).
   - *Formalization*: `admmHObjective_add_eq` and `admmHObjective_le_of_normal_eq` in [`AdmmOptimization.lean`](Papers/arxiv_2310_14745/AdmmOptimization.lean) establish the exact quadratic expansion and global optimality of the normal equation $\mathbf{H}(\mathbf{A}\mathbf{A}^{\mathrm{H}} + \frac{\rho}{2}\mathbf{I}) = \mathbf{Y}\mathbf{A}^{\mathrm{H}} + \frac{\rho}{2}\mathbf{R}_0 - \mathbf{C}$.

4. **Receiver steering vector upper index limit (Section III-E, Eq. (47); cf. Eq. (49) at `manuscript.tex:471, 483`)**:
   - *Source statement*: Eq. (47) (`manuscript.tex:471`, preceding the LoS channel initialization in Eq. (49) at `manuscript.tex:483`) writes $\mathbf{a}_{\mathrm{RX}}(\hat{\theta}_{\mathrm{RX}}) = \frac{1}{\sqrt{M}}[1, e^{-j 2\pi \hat{\theta}_{\mathrm{RX}}}, \ldots, e^{-j 2\pi (N-1)\hat{\theta}_{\mathrm{RX}}}]^{\mathrm{T}}$.
   - *Discrepancy*: For an $M$-antenna receiver, the final exponent index is $M - 1$ rather than $N - 1$ whenever $M \neq N$.
   - *Formalization*: `steeringVector M θ_RX` in [`ChannelModel.lean`](Papers/arxiv_2310_14745/ChannelModel.lean) indexes over `Fin M` ($0, \ldots, M - 1$).

## Source & Attribution

- **Title**: *Time-Domain Channel Estimation for Extremely Large MIMO THz Communication Systems Under Dual-Wideband Fading Conditions*
- **Author(s)**: Evangelos Vlachos, Aryan Kaushik, Yonina C. Eldar, George C. Alexandropoulos
- **Copyright**: Copyright © 2023 Evangelos Vlachos, Aryan Kaushik, Yonina C. Eldar, George C. Alexandropoulos (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2310.14745 (`arXiv:2310.14745v1`); arXiv cs.IT (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all analytical propositions, algebraic matrix factorizations, propagation-delay inequalities, and optimization reformulations in Sections II–III of `arXiv:2310.14745v1` under standard Lean axioms:

1. **Wideband Channel Model & Combined TX-RX Beam-Squint Bounds (`ChannelModel.lean`)**:
   - Multi-path Saleh–Valenzuela baseband channel gains $h_{m,n,\ell} = \bar{\alpha}_\ell c_{m,n,\ell}$, per-antenna channel vectors $\mathbf{h}_m$, and the block-diagonal effective channel matrix $\mathbf{H} = \mathrm{blkdiag}(\mathbf{h}_1^{\mathrm{T}}, \ldots, \mathbf{h}_M^{\mathrm{T}})$ (Eq. (4) and Eq. (12)).
   - Combined transmitter–receiver aperture propagation delay $\tau_{m,n,\ell} = d_{m,n,\ell}/c$, proving the sharp bounds $-\frac{M + N - 2}{2 f_c} \le \tau_{m,n,\ell} \le \frac{M + N - 2}{2 f_c}$ for angles in $[-\pi/2, \pi/2]$ and the aliasing-free regime $T_s > \tau_{m,n,\ell}$ together with $M + N \le \lceil 2 f_c T_s + 2 \rceil$ (Section II-C, Eqs. (8)–(10)).
   - Normalized uniform linear array steering vectors $\mathbf{a}(\theta)$ and rank-one line-of-sight (LoS) initial channel matrix $\mathbf{H}_{\mathrm{LoS}}^{(0)}$ (Section III-E, Eqs. (47)–(49)), proving unit Euclidean and Frobenius energy identities.

2. **Time-Domain Input–Output Factorization & Beamspace Decomposition (`SignalFactorization.lean`)**:
   - **Proposition 1 (Section III-A, Eqs. (11)–(14))**: Kronecker and block-diagonal construction of the training-symbol matrix $\mathbf{\Phi}$ and binary delay-indicator matrix $\mathbf{E} = \mathbf{I}_T \otimes \mathbf{e}$, proving $\mathbf{Y} = \mathbf{H}\mathbf{\Phi}\mathbf{E} + \mathbf{N}$ both in full multi-tap generality ($L_t$ filter taps) and in the single-tap specialization ($L_t = 1$).
   - **Proposition 2 (Section III-C; Eq. (22) for $\mathbf{H} = \mathbf{F}_1 \mathbf{Z} \mathbf{F}_2$ and Eqs. (23)–(24) for $\mathbf{F}_1, \mathbf{F}_2$)**: Block-sparse beamspace factorization $\mathbf{H} = \mathbf{F}_1 \mathbf{Z} \mathbf{F}_2$ via receive/transmit Fourier-beamspace dictionaries and per-path rank-one outer products, plus scale invariance of the delay-support kernel under nonzero complex gain rescaling (Section III-E).

3. **ADMM Subproblem Reformulations & Optimality (`AdmmOptimization.lean`)**:
   - Frobenius polarization identity $\Vert \mathbf{A} + \mathbf{B} \Vert_{\mathrm{F}}^2 = \Vert \mathbf{A} \Vert_{\mathrm{F}}^2 + \Vert \mathbf{B} \Vert_{\mathrm{F}}^2 + \operatorname{Re}\operatorname{tr}(\langle \mathbf{A}, \mathbf{B} \rangle)$ for the symmetrized Hermitian bracket $\langle \mathbf{X}, \mathbf{Y} \rangle = \mathbf{X}^{\mathrm{H}}\mathbf{Y} + \mathbf{Y}^{\mathrm{H}}\mathbf{X}$ (Table I).
   - Exact completing-the-square equivalence between the ADMM $\mathbf{Z}$-Lagrangian (Eq. (35)) and the shifted LASSO objective (Eq. (39)) up to $\frac{2}{\rho}\Vert \mathbf{C} \Vert_{\mathrm{F}}^2$.
   - Exact quadratic perturbation expansion and global optimality of the normal equation for both the ADMM $\mathbf{H}$-subproblem (Eqs. (36), (44)) and the decoupled least-squares subproblem $\mathcal{OP}_2$ (Eq. (21) and Algorithm 1, Step 4).

4. **Source Discrepancies & Counterexamples (`ErrataExamples.lean`)**:
   - Compiling Lean counterexamples documenting minor index and gradient typographical discrepancies in `manuscript.tex`; see [Formalization Notes](#formalization-notes).

Section IV of `arXiv:2310.14745v1` presents Monte-Carlo MATLAB simulation plots (convergence curves and NMSE comparisons against SNR and training length) rather than formal mathematical claims and is not formalized.

## Module Map

- [`Papers/arxiv_2310_14745.lean`](Papers/arxiv_2310_14745/): Top-level umbrella module re-exporting the formalization.
- [`Papers/arxiv_2310_14745/ChannelModel.lean`](Papers/arxiv_2310_14745/ChannelModel.lean): Wideband channel definitions, beam-squint aperture delay bounds, and LoS steering initialization.
- [`Papers/arxiv_2310_14745/SignalFactorization.lean`](Papers/arxiv_2310_14745/SignalFactorization.lean): Proposition 1 ($\mathbf{Y} = \mathbf{H}\mathbf{\Phi}\mathbf{E} + \mathbf{N}$), Proposition 2 ($\mathbf{H} = \mathbf{F}_1 \mathbf{Z} \mathbf{F}_2$), and amplitude-scale invariance.
- [`Papers/arxiv_2310_14745/AdmmOptimization.lean`](Papers/arxiv_2310_14745/AdmmOptimization.lean): Frobenius bracket identities, $\mathbf{Z}$-subproblem completing-the-square equivalence, and $\mathbf{H}$-subproblem optimality.
- [`Papers/arxiv_2310_14745/ErrataExamples.lean`](Papers/arxiv_2310_14745/ErrataExamples.lean): Concrete compiling counterexamples for source statement discrepancies.
