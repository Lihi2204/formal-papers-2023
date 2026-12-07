# Quantized Phase-Shift Design of Active IRS for Integrated Sensing and Communications

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Zahra Esmaeilbeig, Arian Eamaz, Kumar Vijay Mishra, and Mojtaba
Soltanalian, *Quantized Phase-Shift Design of Active IRS for Integrated Sensing and
Communications* (`arXiv:2303.05701v2`), built from the compiled source
`ICASSP_2023.tex`.

## Formalization Notes

All observations below are grounded strictly in the compiled text of
`ICASSP_2023.tex` (`arXiv:2303.05701v2`), excluding commented-out
draft fragments and `\begin{comment}` blocks. Every discrepancy listed below is paired with a
machine-checked counterexample or comparison theorem in `Papers/arxiv-2303.05701/Errata.lean`
under standard Lean axioms.

### 1. UPA Steering Vector Kronecker Product and Axis Formula (`ICASSP_2023.tex:105`)

- **Compiled source text**: Defines `a(θ_h, θ_v) = a_x(θ_h, θ_v) ⊗ a_x(θ_h, θ_v)`, and writes
  the identical phase factor `cos θ_h sin θ_v` in both `a_x(θ_h, θ_v)` (`L_x` entries) and
  `a_y(θ_h, θ_v)` (`L_y` entries).
- **Note**: For a rectangular `L_x × L_y` UPA with `L_x ≠ L_y`, `a_x ⊗ a_x` has dimension
  `L_x^2 ≠ L_x L_y` (and unit-entry squared norm `L_x^2 ≠ L_x L_y`), whereas the intended tensor
  product over the two planar axes is `a_x ⊗ a_y` (`Fin Lx × Fin Ly → ℂ`).
- **Formalization and verification**: `Model.lean` defines `steeringVector` as the `L_x × L_y`
  Kronecker product `a_x ⊗ a_y`, while downstream Proposition 1 and Sections 3–4 are stated for
  arbitrary steering vectors `a : ι → ℂ`. `Errata.lean` proves `erratum_upa_steering_norm_ne`
  (`‖a_x ⊗ a_x‖_2^2 ≠ ‖a_x ⊗ a_y‖_2^2` whenever `0 < L_x` and `L_x ≠ L_y`).

### 2. Quantized Phase Set Indexing and Levels vs. Bits (`ICASSP_2023.tex:113,472`)

- **Compiled source text**: Eq. (1) (`ICASSP_2023.tex:113`) prints
  `\Psi_M = {1, 2π/M, ..., 2π(M-1)/M}`; later (`ICASSP_2023.tex:472`), the text refers to `M`
  as "the number of quantization bits $M$" while noting that increasing `M` enlarges the feasible
  set of `\mathcal{P}_1`.
- **Note**:
  1. Starting `\Psi_M` at `1` radians instead of `0` omits the zero-phase symbol `e^{j 0} = 1`
     from `\Omega_M^L`.
  2. Treating `M` as an arbitrary integer level count does not guarantee monotonicity `\Omega_M^L
     ⊆ \Omega_{M'}^L` (for instance, `-1 ∈ \Omega_2^1 \setminus \Omega_3^1`); inclusion holds when
     the level count is multiplied by a positive integer (e.g., `2^b ⊆ 2^{b+1}` as bit depth `b`
     increases).
- **Formalization and verification**: `Model.lean` defines `quantizedPhaseSet` and `polyphaseSet`
  with standard `0`-based angles `2π k / M` (`0 ≤ k < M`), proves `polyphaseSet_subset_mul`, and
  retains `polyphaseSetLiteral` for comparison. `Errata.lean` proves
  `erratum_polyphaseSetLiteral_missing_one` and `erratum_polyphaseSet_two_not_subset_three`.

### 3. Direct Communications Channel Dimension (`ICASSP_2023.tex:134,136`)

- **Compiled source text**: Declares `F ∈ ℂ^{N × N}`, `H ∈ ℂ^{K × L}`, and `G ∈ ℂ^{L × N}` while
  forming `C = F + H Φ G` for `K` communications users (`\mby_c ∈ ℂ^{K × 1}`).
- **Note**: `H Φ G` has shape `K × N`, so matrix addition `F + H Φ G` requires
  `F ∈ ℂ^{K × N}` whenever the number of users `K` differs from the number of DFBS antennas `N`.
- **Formalization and verification**: `Model.lean` types `commChannelMatrix` on conformable
  `F : Matrix κ ν ℂ`. `Errata.lean` constructs the `K = 3, N = 2` non-vacuity witness
  `commChannelMatrix witnessF witnessH witnessG ...` in `Matrix (Fin 3) (Fin 2) ℂ` and verifies
  `erratum_commChannel_nonSquare`.

### 4. Missing Conjugate Transpose in `(2,2)` Block of `\tilde{\Omega}` (`ICASSP_2023.tex:186,216`)

- **Compiled source text**: Proposition 1 (Eq. (7), `ICASSP_2023.tex:186`) and its proof
  (Eq. (11), `ICASSP_2023.tex:216`) write the `(2,2)` scalar block of `\tilde{\Omega}` as
  `\tilde{F} \hat{Q} \tilde{F}`.
- **Note**: Because `\tilde{F} = \vec{F}` is a column vector, the Hermitian quadratic form
  `(\tilde{F} + \tilde{G} T v)^H \hat{Q} (\tilde{F} + \tilde{G} T v)` produces
  `\tilde{F}^H \hat{Q} \tilde{F}` in the `(2,2)` entry. Without the conjugate transpose (and the
  corresponding complex conjugation), `\tilde{F}^T \hat{Q} \tilde{F}` is neither dimensionally
  a Hermitian scalar product over `ℂ` nor positive semidefinite for complex `F`.
- **Formalization and verification**: `Proposition1.lean` uses `star (tildeF F) ⬝ᵥ (hatQ κ P *ᵥ
  tildeF F)` in `tildeOmega`, proving `tildeOmega_posSemidef` and `snrComm_eq_quadForm`.
  `Errata.lean` proves `erratum_tildeOmega_missing_conjTranspose` on `F = !![I]` (`1 × 1`), where
  `SNR_c = 1` and `Re(barVec 0^H tildeOmega barVec 0) = 1`, while the unconjugated corner gives
  `-1 < 0`.

### 5. Spurious `\vec`, Missing Trace, and Positive Definiteness in Section 3 (`ICASSP_2023.tex:312-332`)

- **Compiled source text**:
  - Lines `312` and `322` write `\mbI_K \otimes \vec{\mbP \mbP^H}` in the expansion of
    `‖P P^H - R_D‖_F^2` and in `\breve{\Omega}(\tilde{p})`; line `313` prints the constant term
    as `\mbR_D^H \mbR_D`.
  - Line `323` sets `\lambda_M` to the maximum eigenvalue of `\breve{\Omega}` and asserts that
    `\hat{\Omega} = \lambda_M I - \breve{\Omega}` is positive definite.
  - Line `332` writes `\lambda_M P_0` in place of `\lambda_M P_T`.
- **Discrepancies**:
  1. For `P ∈ ℂ^{N × K}`, `I_K ⊗ \vec{P P^H}` has shape `(K N^2) × K` rather than the `(KN) × (KN)`
     shape required by `\tilde{p}^H (\cdot) \tilde{p}` (`\tilde{p} ∈ ℂ^{KN}`); the conformable
     Kronecker matrix is `I_K ⊗ (P P^H)`.
  2. The scalar constant term in `‖P P^H - R_D‖_F^2` is `\Tr{R_D^H R_D} = ‖R_D‖_F^2`, not the
     `N × N` matrix `R_D^H R_D`.
  3. At exact equality `\lambda_M = \lambda_{\max}(\breve{\Omega})`, `\hat{\Omega}` has `0` as an
     eigenvalue and is positive semidefinite rather than strictly positive definite; strict
     positive definiteness holds whenever `\lambda_M > \lambda_{\max}(\breve{\Omega})`.
- **Formalization and verification**: `ProblemFormulation.lean` uses `I_K ⊗ (P * P^H)` and
  `‖R_D‖_F^2` in `breveOmega` and `frobenius_penalty_eq`, and establishes both
  `hatOmega_posSemidef_of_maxEigenvalue_le` (`\lambda_M ≥ \lambda_{\max}`) and
  `hatOmega_posDef_of_maxEigenvalue_lt` (`\lambda_M > \lambda_{\max}`), using `P_T` in
  `hatOmega_quadForm_eq`. `Errata.lean` proves `erratum_kron_vec_dim_mismatch`,
  `erratum_penalty_missing_trace` (on the nonzero active-IRS witness `witnessRD = witnessP *
  witnessP^H` with `P_T = 1`, where `‖R_D‖_F^2 = 1` while `(R_D^H R_D)_{1,1} = 0`), and
  `erratum_hatOmega_not_posDef_at_maxEigenvalue`.

### 6. `(2,2)` Block Constants in Augmented Bi-Quadratic Matrices (`ICASSP_2023.tex:358,369,396`)

- **Compiled source text**: `\mathcal{P}_2^{(4)}` (Eq. (24), `ICASSP_2023.tex:358`), `\mathcal{P}_2^{(5)}`
  (Eq. (25), `ICASSP_2023.tex:369`), and `\mathcal{P}_2^{(6)}` (Eq. (27), `ICASSP_2023.tex:396`) place `2 τ P_{IRS}`,
  `\check{\lambda} - 2 τ P_{IRS}`, and `\breve{\lambda} - 2 \breve{\tau} L` in the `(2,2)` scalar
  blocks of `\mathcal{E}`, `\check{\mathcal{E}}`, and `\mathcal{K}`.
- **Note**: Because the augmented vectors `\bar{b}_i = [b_i^T, 1]^T` and
  `\bar{u}_i = [u_i^T, 1]^T` have squared norms `‖\bar{b}_i‖_2^2 = P_{IRS} + 1` and
  `‖\bar{u}_i‖_2^2 = L + 1`, expanding `\tau ‖\bar{b}_i - \bar{b}_j‖_2^2` and
  `\breve{\tau} ‖\bar{u}_i - \bar{u}_j‖_2^2` yields `2 τ (P_{IRS} + 1)` and
  `2 \breve{\tau} (L + 1)` in the `(2,2)` block. Since the additive difference (`2 τ` or
  `2 \breve{\tau}`) is constant across feasible iterates on the sphere, argmin/argmax ordering is
  preserved (`p2_argmin_regLagrangianB_iff_argmax_checkCalE`,
  `p2_argmin_regLagrangianU_iff_argmax_calK`), while the quadratic form values differ by `2 τ` and
  `2 \breve{\tau}`.
- **Formalization and verification**: `Algorithm.lean` formalizes both the literal matrices
  (`calE`, `calK`) and the exact-identity matrices (`calEExact`, `calKExact`), proving the exact
  offset formulas `regLagrangianB_eq_calE_quadForm_add` and `regLagrangianU_eq_calK_quadForm_add`.
  `Errata.lean` verifies `erratum_calE_quadForm_offset` and `erratum_calK_quadForm_offset` on the
  active-IRS ISAC witness (`IsActiveIrsGain witnessGain`, `P_{IRS} = 8`, `P_T = 1`, `β = 1/2`,
  `τ = \breve{τ} = 1`, and `\breve{\lambda} = \lambda_{\max}(\mathcal{K}_0)` so `calK` is
  positive semidefinite).

### 7. Pre-Truncation Normalization and Selector Dimension in Power Iterations (`ICASSP_2023.tex:376,430,436,440`)

- **Compiled source text**: Eq. (26) (`ICASSP_2023.tex:376`) and the precoder power-iteration update (`ICASSP_2023.tex:440`) apply `\bar{I}` and
  `\tilde{I}` after dividing by the full `(L + 2)`- or `(KN + 1)`-dimensional Euclidean norm of the
  matrix-vector product; line `430` writes `\max_{b_j}` under `\mathcal{P}_3^{(3)}`, and line `436`
  writes `\bar{\tilde{p}}_j = [\bar{u}_j^T, 1]^T` and `\tilde{I} ∈ ℝ^{L × (L+1)}`.
- **Discrepancies**:
  1. For `P ∈ ℂ^{N × K}`, `\tilde{p}_j = \vec{P_j} ∈ ℂ^{KN}`, so `\mathcal{P}_3^{(3)}` maximizes
     over `\tilde{p}_j`, `\bar{\tilde{p}}_j = [\tilde{p}_j^T, 1]^T`, and `\tilde{I}` has shape
     `KN × (KN + 1)` rather than `L × (L + 1)`.
  2. Normalizing before truncating with `\bar{I}` or `\tilde{I}` yields
     `‖b_j^{(t+1)}‖_2^2 = P_{IRS} ‖\bar{I} w‖_2^2 / ‖w‖_2^2 < P_{IRS}` and
     `‖P_j^{(t+1)}‖_F^2 = P_T ‖\tilde{I} w‖_2^2 / ‖w‖_2^2 < P_T` strictly whenever any discarded
     tail entry is nonzero (preserving `≤ P_{IRS}` and `≤ P_T` rather than equality).
- **Formalization and verification**: `Algorithm.lean` uses the conformable selector
  `prefixSelectMat1 (μ × ν)` and proves `norm_sq_powerIterStepB_eq_mul_ratio`,
  `norm_sq_powerIterStepB_le`, `norm_sq_powerIterStepB_lt_of_tail_ne`,
  `frobenius_norm_sq_powerIterStepP_eq_mul_ratio`, `frobenius_norm_sq_powerIterStepP_le`, and
  `frobenius_norm_sq_powerIterStepP_lt_of_tail_ne`. `Errata.lean` exhibits explicit strict
  power-loss witnesses in `erratum_powerIterStepB_strict_power_loss` (using the positive
  semidefinite diagonally loaded matrix `\check{\mathcal{E}}(witnessGain)` on the active-IRS
  witness with `P_{IRS} = 8`) and `erratum_powerIterStepP_strict_power_loss` (using the positive
  semidefinite diagonally loaded matrix `\mathcal{B}(witnessP)` on the witness with `P_T = 1`).

### 8. Continuous-Phase MaRLI Limit Parameters (`ICASSP_2023.tex:412-415`)

- **Compiled source text**: States that for the continuous-valued phase-shift scenario (`M → ∞`
  and `{\nu_1, \nu_2} = 0`), Eq. (28) reduces to the unit-modulus phase projection
  `\bar{I} e^{j \arg(\mathcal{K}(u_i^{(t)}) \bar{\bar{u}}_j^{(t)})}`.
- **Note**: When `\nu_1 = \nu_2 = 0` (`M ≠ 0`), `|z|^{e^{-\nu_1 t}} = |z|^1 = |z|` and
  `e^{-\nu_2 t} = 1`, so the scalar MaRLI operator evaluates identically to `z` itself
  (`marliRelaxationScalar_zero_params`), preserving non-unit amplitudes `‖z‖ ≠ 1`. The unit-modulus
  phase projection arises either by taking `M → ∞` after exact quantization
  (`marliQuantize_tendsto_unitPhase`) or by letting `t → ∞` with `0 < \nu_1` and `\nu_2 = 0`
  (`marliRelaxationScalar_tendsto_unitPhase_of_nu2_zero`).
- **Formalization and verification**: `Marli.lean` proves all three theorems, and `Errata.lean`
  proves `erratum_marli_zero_params_not_unimodular`.

## Source & Attribution

- **Title**: *Quantized Phase-Shift Design of Active IRS for Integrated Sensing and Communications*
- **Author(s)**: Zahra Esmaeilbeig, Arian Eamaz, Kumar Vijay Mishra, Mojtaba Soltanalian
- **Copyright**: Copyright © 2023 Zahra Esmaeilbeig, Arian Eamaz, Kumar Vijay Mishra, Mojtaba Soltanalian (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2303.05701 (`arXiv:2303.05701v2`); DOI: https://doi.org/10.1109/ICASSPW59220.2023.10193039; 2023 IEEE International Conference on Acoustics, Speech, and   Signal Processing Workshops (ICASSPW)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification Assumptions

All declarations in `Papers.arxiv_2303_05701` are proved **under standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`) with no external axioms or unproven postulates.

- **Formalized in full**:
  - **Section 1–2 (`Model.lean`, `Marli.lean`)**: uniform planar array (UPA) IRS steering vectors
    and unit-modulus identities, active/passive gain-phase decomposition `v = b ⊙ u`, discrete
    `M`-ary polyphase constellations `\Omega_M^L` with root-of-unity and doubling monotonicity
    properties, continuous-time DFBS signal model and transmit covariance `R_D = P P^H`, effective
    NLoS channels `C` and `R`, and output SNRs `SNR_c`, `SNR_r`, `SNR_T`.
  - **Proposition 1 (`Proposition1.lean`)**: vectorization and Kronecker–Hadamard reformulations
    of `SNR_c` (Eqs. (11), (7), (8)) and quartic Kronecker
    reformulations of `SNR_r` (Eqs. (9), (10)), together with Hermiticity and
    positive semidefiniteness of all reformulated quadratic kernels.
  - **Section 3 (`ProblemFormulation.lean`)**: weighted ISAC design problem `\mathcal{P}_1`
    (Eq. (12)), IRS beamforming subproblems `\mathcal{P}_2`, `\mathcal{P}_2^{(1)}`,
    `\mathcal{P}_2^{(2)}` (Eqs. (13)–(15)), and DFBS precoder subproblems
    `\mathcal{P}_3`, `\mathcal{P}_3^{(1)}`, `\mathcal{P}_3^{(2)}` (Eqs. (16)–(20)),
    including spectral diagonal-loading PSD/PD characterizations and exact objective-ordering
    equivalences.
  - **Section 4 (`Marli.lean`, `Algorithm.lean`)**: nearest-integer rounding (`[x]`, `{x}`), MaRLI
    relaxation and exact discrete quantization convergence as `t → ∞` and in the continuous-phase
    limit `M → ∞` (Eq. (28)), bi-quadratic splitting and regularized Lagrangians
    (`\mathcal{E}`, `\mathcal{K}`, `\mathcal{B}` across `\mathcal{P}_2^{(3)}`–`\mathcal{P}_2^{(6)}`
    and `\mathcal{P}_3^{(3)}`), power-iteration squared-norm ratios and strict power-loss bounds
    under pre-truncation normalization (Eq. (26), `ICASSP_2023.tex:440`), and the outer stopping
    criterion.
  - **Intended-domain non-vacuity and compiled formalization notes (`Errata.lean`)**: a concrete non-degenerate
    active-IRS ISAC configuration (`K = 3 ≠ N = 2`, `L = 2 × 1`, `M = 4`, blocked LoS `F = 0`,
    active gain `2 > 1`) jointly satisfying all feasibility, strict SNR positivity, and kernel PSD
    predicates, alongside formal Lean counterexamples for compiled statement discrepancies (see
    `## Formalization Notes`).
- **Outside formalization scope**:
  - Numerical Monte-Carlo simulations in Section 5 (`Fig. 2`, Rician fading channels and dBm plot
    benchmarks).
  - Heuristic global convergence guarantees for the overall cyclic non-monotonic MaRLI outer loop
    (which the paper itself notes is not a monotonic local optimizer; `ICASSP_2023.tex:472`).

## Module & Declaration Map

| Paper Reference | Compiled Source Location | Lean Module | Key Declarations |
|:--- |:--- |:--- |:--- |
| Sec. 1 rounding `[x]`, `{x}` | `ICASSP_2023.tex:98` | `Marli.lean` | `nearestInt`, `fractPart`, `nearestInt_is_closest`, `abs_fractPart_le_half` |
| Sec. 2 steering & IRS matrix | `ICASSP_2023.tex:104-108` | `Model.lean` | `steeringAxis`, `steeringVector`, `irsResponseVector`, `irsMatrix`, `IsActiveIrsGain`, `IsPassiveIrsGain` |
| Eq. (1) polyphase set `\Omega_M^L` | `ICASSP_2023.tex:110-113` | `Model.lean` | `quantizedPhaseSet`, `polyphaseSet`, `pow_eq_one_of_mem_polyphaseSet`, `polyphaseSet_subset_mul` |
| Sec. 2 CT waveform, channels, SNRs | `ICASSP_2023.tex:117-170` | `Model.lean` | `rectPulse`, `dfbsTxSignal`, `dfbsRxEcho`, `txCovariance`, `commChannelMatrix`, `radarTargetMatrix`, `snrComm`, `snrRadar`, `snrTotal` |
| Proposition 1 (Eqs. (7), (8), (11)) | `ICASSP_2023.tex:175-193,210-222` | `Proposition1.lean` | `barVec`, `diagSelMat_mulVec_eq_vec_diagonal`, `vec_commChannelMatrix`, `tildeOmega`, `snrComm_eq_quadForm`, `snrComm_eq_separated_u`, `snrComm_eq_separated_b` |
| Proposition 1 (Eqs. (9), (10)) | `ICASSP_2023.tex:196-207` | `Proposition1.lean` | `omegaRadar`, `QRadar`, `QRadar1`, `QRadar2`, `snrRadar_eq_quarticForm`, `snrRadar_eq_separated_u`, `snrRadar_eq_separated_b` |
| Sec. 3 `\mathcal{P}_1`, `\mathcal{P}_2`, `\mathcal{P}_2^{(1)}`, `\mathcal{P}_2^{(2)}` | `ICASSP_2023.tex:250-284` | `ProblemFormulation.lean` | `snrTotalOfParams`, `IsP1Feasible`, `checkOmega`, `checkOmega1`, `checkOmega2`, `snrTotal_eq_quadForm`, `snrTotal_eq_separated_b`, `snrTotal_eq_separated_u` |
| Sec. 3 `\mathcal{P}_3`, diagonal loading `\breve{Z}` | `ICASSP_2023.tex:291-303` | `ProblemFormulation.lean` | `precoderWeightMatrix`, `checkZ`, `IsP3Feasible`, `snrTotal_eq_checkZ_quadForm`, `diagonalLoad_posSemidef_of_maxEigenvalue_le`, `breveZ`, `p3_argmin_breveZ_iff_argmax_snrTotal` |
| Sec. 3 `\mathcal{P}_3^{(1)}`, `\mathcal{P}_3^{(2)}` | `ICASSP_2023.tex:306-332` | `ProblemFormulation.lean` | `frobenius_penalty_eq`, `breveOmega`, `p3_regObjective_eq_breveOmega_quadForm`, `hatOmega`, `hatOmega_posSemidef_of_maxEigenvalue_le`, `hatOmega_posDef_of_maxEigenvalue_lt`, `p3_hatOmega_argmax_iff_argmin_breveOmega` |
| Sec. 4 `\mathcal{P}_2^{(3)}`–`\mathcal{P}_2^{(5)}`, Eq. (26) | `ICASSP_2023.tex:344-382` | `Algorithm.lean` | `barBarVec`, `prefixSelectMat2`, `regLagrangianB_obj`, `calE`, `calEExact`, `checkCalE`, `p2_argmin_regLagrangianB_iff_argmax_checkCalE`, `powerIterStepB`, `norm_sq_powerIterStepB_le`, `norm_sq_powerIterStepB_lt_of_tail_ne` |
| Sec. 4 `\mathcal{P}_2^{(6)}`, MaRLI Eq. (28) | `ICASSP_2023.tex:393-416` | `Marli.lean`, `Algorithm.lean` | `marliQuantize`, `marliRelaxationScalar`, `marliRelaxationScalar_tendsto_quantize`, `marliQuantize_tendsto_unitPhase`, `calKPre`, `calK`, `calKExact`, `p2_argmin_regLagrangianU_iff_argmax_calK`, `powerIterStepU`, `powerIterStepUQuantized` |
| Sec. 4 `\mathcal{P}_3^{(3)}`, precoder power iteration, stopping rule | `ICASSP_2023.tex:429-458` | `Algorithm.lean` | `prefixSelectMat1`, `regLagrangianP_obj`, `calBPre`, `calB`, `regLagrangianP_eq_calB_quadForm`, `p3_argmin_regLagrangianP_iff_argmax_calB`, `powerIterStepP`, `frobenius_norm_sq_powerIterStepP_le`, `isacStoppingMet` |
| Joint witness & compiled formalization notes | `ICASSP_2023.tex:105-472` | `Errata.lean` | `activeIrsIsac_joint_nonvacuity`, `erratum_*` |

See `## Formalization Notes` for a detailed record of all statement discrepancies observed
in `arXiv:2303.05701v2` and their verified counterexamples.
