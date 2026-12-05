# Accelerating 128-bit Floating-Point Matrix Multiplication on FPGAs (`arXiv:2306.04087v1`)

- **Authors:** Fumiya Kono, Naohito Nakasato, and Maho Nakata
- **Title:** *Accelerating 128-bit Floating-Point Matrix Multiplication on FPGAs*
- **Source Version:** `arXiv:2306.04087v1` (<https://arxiv.org/abs/2306.04087>)
- **Umbrella Module:** `Papers.«arxiv-2306.04087»` (`Papers/arxiv-2306.04087.lean`)

## Formalization Notes

The notes below record three minor typographical discrepancies in the compiled LaTeX source
(`rgemm_fccm23.tex`) of Fumiya Kono, Naohito Nakasato, and
Maho Nakata, *"Accelerating 128-bit Floating-Point Matrix Multiplication on FPGAs"*
(`arXiv:2306.04087v1`). Each item includes machine-checked counterexamples and repaired
formulations in `Papers/arxiv-2306.04087/Errata.lean`.

### 1. Column Dimension of Sub-Matrix $A_{21}$ in Blocked LU Step 1

- **Source Location:** `arXiv:2306.04087v1`, Section V-A, Step 1.
- **Compiled Text:**
  > Divide $A$ into 4 sub-matrices: $A_{11} \in \mathbb{R}^{b\times b}$, $A_{12} \in \mathbb{R}^{b\times (n-b)}$, $A_{21} \in \mathbb{R}^{(n-b)\times n}$, and $A_{22} \in \mathbb{R}^{(n-b)\times (n-b)}$.
- **Discrepancy:** Since $A \in \mathbb{R}^{n \times n}$ has $n = b + (n - b)$ columns and the upper-left block $A_{11}$ spans $b$ columns, the lower-left block $A_{21}$ has $n - b$ rows and $b$ columns, i.e., $A_{21} \in \mathbb{R}^{(n-b) \times b}$ (required for $L_{21} U_{11} = A_{21}$ in Step 4 with $U_{11} \in \mathbb{R}^{b \times b}$ and $L_{21} \in \mathbb{R}^{(n-b) \times b}$). The stated dimension $(n - b) \times n$ equals $(n - b) \times b$ only when $b = n$ (empty trailing block $n - b = 0$).
- **Formal Verification & Repair:** Proved in `Papers/arxiv-2306.04087/Errata.lean` via
  `errata1_dims_equal_iff`, `errata1_counterexample_dims_4_1` (for $n = 4, b = 1$), and
  `errata1_repaired_col_partition`.

### 2. Missing Subtraction in Trailing Schur-Complement Update of $A_{22}$

- **Source Location:** `arXiv:2306.04087v1`, Figure 7 and Section V-C.
- **Compiled Text:**
  > The blocked LU decomposition algorithm *Rgetrf* outlined in Sec. V-A employs the *Rgemm* operation to compute $A_{22} = L_{21} U_{12}$ ...
  (and Figure 7 labels the trailing sub-matrix block $A_{22} = L_{21} U_{12}$).
- **Discrepancy:** As stated correctly in Section V-A, Step 5, updating the trailing block overwrites $A_{22}$ with the Schur complement $A'_{22} = A_{22} - L_{21} U_{12}$. Omitting the $A_{22} - (\cdot)$ term equates the initial trailing block with the rank-$b$ product $L_{21} U_{12}$.
- **Formal Verification & Repair:** Proved in `Papers/arxiv-2306.04087/Errata.lean` via
  `errata2_counterexample_spd_2x2` on the nonsingular $2 \times 2$ symmetric positive-definite matrix
  $A = \begin{pmatrix} 2 & 1 \\ 1 & 2 \end{pmatrix}$ with block size $b = 1$, where
  $L_{21} U_{12} = (1/2) \ne (2) = A_{22}$ while $A'_{22} = A_{22} - L_{21} U_{12} = (3/2)$ yields
  exact $L U = A$ (`errata2_repaired_schur_complement`).

### 3. Transposed Dimensions of Panel Factors $L_{21}$ and $U_{12}$

- **Source Location:** `arXiv:2306.04087v1`, Section V-C.
- **Compiled Text:**
  > $L_{21}$ and $U_{12}$ are matrices of dimensions $b \times k$ and $k \times b$, respectively. During the loop from step 2 to step 6, $k$ is reduced as $k = n - pb$, where $p$ represents the iteration number starting from $p = 1$.
- **Discrepancy:** At iteration $p$ with trailing dimension $k = n - pb$, $L_{21}$ is a tall-skinny matrix of size $k \times b$ and $U_{12}$ is a wide-skinny matrix of size $b \times k$ (matching $A_{21} \in \mathbb{R}^{k \times b}$ and $A_{12} \in \mathbb{R}^{b \times k}$), so that the outer product $L_{21} U_{12}$ has dimension $k \times k$ matching the trailing block $A_{22} \in \mathbb{R}^{k \times k}$. Multiplying a $(b \times k)$ matrix by a $(k \times b)$ matrix instead produces a $b \times b$ matrix, which disagrees with $k \times k$ whenever $k \ne b$.
- **Formal Verification & Repair:** Proved in `Papers/arxiv-2306.04087/Errata.lean` via
  `errata3_product_dims_iff`, `errata3_counterexample_iter1` (for $n = 6, b = 2, p = 1, k = 4$),
  and `errata3_repaired_dimensions`.

## Source & Attribution

- **Title:** Accelerating 128-bit Floating-Point Matrix Multiplication on FPGAs
- **Creators / Authors:** Fumiya Kono, Naohito Nakasato, and Maho Nakata
- **Copyright Notice:** Copyright © 2023 Fumiya Kono, Naohito Nakasato, and Maho Nakata
- **Source Preprint:** `arXiv:2306.04087v1` — <https://arxiv.org/abs/2306.04087> (cs.DC, 2023)
- **License:** Creative Commons Attribution 4.0 International (CC BY 4.0) —
  <https://creativecommons.org/licenses/by/4.0/> (legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties:** The source work and this formalization are provided as-is
  without warranties of any kind (see CC BY 4.0, Section 5).
- **Adaptation Notice:** The Lean 4 source modules (`Papers/arxiv-2306.04087.lean`,
  `Papers/arxiv-2306.04087/*.lean`), and `README.md` constitute an AI-generated
  adapted work derived from `arXiv:2306.04087v1`.
- **Non-Endorsement:** This formalization does not imply endorsement by the original authors
  or licensors.

## Scope & Formalization Boundaries

All theorems in `Papers.arxiv_2306_04087` are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

- **Formalized Mathematical Content:**
  1. IEEE 754 quadruple-precision (`binary128`, `_Float128`) parameters (`p = 113`, `N_Byte = 16`,
     unit roundoff `2 ^ (-113)`), round-to-nearest absorption and resolution bounds around `1`,
     host–FPGA GEMM partitioning ($C = \alpha A B + \beta C$ via FPGA $C' = A B$ and host
     scaling/addition, including transpose flags), column-major leading-dimension storage
     (`lda`, `ldb`, `ldc`), operation counts ($2mnk$, $2n^3$), and forward rounding error bounds.
  2. 2-D $P_R \times P_C$ systolic array space-time schedule (`peStepCycle`) and multiply-add
     accumulator (`peAccum`), peak GFlops (`peakGFlops`), measured GFlops (`measuredGFlops`),
     required DRAM bandwidth (`reqBandwidthGBps`), roofline performance bound
     (`measuredGFlops_le_roofline`), on-chip memory tile bandwidth reduction
     (`tiledReqBandwidthGBps`), rectangular PE utilization (`peArrayUtilization`), and exact
     algebraic verification of the Arria10 and Agilex synthesis/bandwidth regimes.
  3. Recursive 6-step blocked LU decomposition (`blocked_lu_factorization`), block triangular
     preservation, unblocked `b = 1` specialization (`dgetrf2`), trailing-submatrix recurrence
     ($k = n - pb$), exact polynomial operation count
     $\frac{2}{3}n^3 - \frac{1}{2}n^2 + \frac{5}{6}n$, asymptotic $\frac{2}{3}n^3$ limit, GEMM
     share limit, and LU performance metric (`luMeasuredGFlops`).
  4. Average matrix $L^1$ discrepancy metric ($E_{\mathrm{L1}}$) with full metric properties and
     `binary128` rounding comparison bound, standard-form PDIPM semidefinite programming primal
     feasibility error (`sdpPrimalFeasError`), relative duality gap (`sdpRelativeGap`), zero-gap
     optimality, central-path boundary singularity ($\det X \det S = \mu^n$), and SDPA FPGA
     offload dispatch rule ($m = n \lor m n k > 10^6$).
  5. Compiled-source discrepancies and amended statements documented in
     `## Formalization Notes` and proved in `Papers/arxiv-2306.04087/Errata.lean`.
- **Empirical Hardware & Benchmark Measurements:** Logic synthesis resource counts, clock
  frequencies (`Fmax`), and runtime measurements on Intel Arria10, Stratix10, and Agilex
  FPGAs (Tables 1–5, Figures 2–6, 8–9) are experimental observations reported in `arXiv:2306.04087v1`;
  this formalization verifies the mathematical equations and regime inequalities governing them.

## Module Overview & Source Correspondence

| Source Location (`arXiv:2306.04087v1`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Sec. 1, Sec. 3.1, Eqs. (1)–(2), Listing 1 (`binary128`, GEMM, `Rgemm`, `mm`) | `Papers/arxiv-2306.04087/Binary128Gemm.lean` | `binary128UnitRoundoff`, `gemmExact`, `fpgaMatMul`, `gemmExact_eq_host_fpga`, `colMajorIdx`, `extractColMajorMatrix`, `matMulFlopCount_square`, `entryAbs_fpgaMatMul_sub_flMatMul_binary128_linear` |
| Fig. 1, Sec. 3.2, Eqs. (3)–(5), Tables 1–3, Figs. 2–6 (`systolic`, `peak`, `flops`, `MBreq`) | `Papers/arxiv-2306.04087/SystolicPerformance.lean` | `peStepCycle`, `systolicPipelineCycles`, `peAccum_eq_fpgaMatMul`, `peakGFlops`, `measuredGFlops`, `reqBandwidthGBps`, `measuredGFlops_le_roofline`, `tiledReqBandwidthGBps`, `peArrayUtilization`, `arria10_8x8_bandwidth_bottleneck`, `agilex_8x16_peak_and_speedup` |
| Sec. 5.1, Fig. 7, Eq. (7), Fig. 8 (`BLU`, `lu`, `flops_lu`, `lu_s10agi`) | `Papers/arxiv-2306.04087/BlockedLU.lean` | `IsLowerTriangular`, `IsUpperTriangular`, `isLowerTriangular_fromBlocks`, `isUpperTriangular_fromBlocks`, `blocked_lu_factorization`, `unblocked_lu_step_specialization`, `trailingDim`, `luFlopSum_eq_poly`, `luFlopSum_asymptotic_tendsto`, `luMeasuredGFlops`, `luGemmShare_tendsto_one` |
| Eq. (6), Sec. 4.2.1, Sec. 5.2, Tables 4–5 (`errs`, `sdpa_table`, `sdpa_table2`) | `Papers/arxiv-2306.04087/ErrorAndSdp.lean` | `matrixAvgL1Error`, `matrixAvgL1Error_fpga_vs_host_binary128`, `sdpPrimalFeasError`, `sdpRelativeGap`, `sdp_zero_relativeGap_optimal`, `IsCentralPathIterate`, `centralPath_det_prod`, `exists_pdipm_singular_limit_witness`, `shouldOffloadSdpaGemm` |
| Sec. V-A (step 1), Fig. 7, Sec. V-C | `Papers/arxiv-2306.04087/Errata.lean` | `errata1_counterexample_dims_4_1`, `errata1_repaired_col_partition`, `errata2_counterexample_spd_2x2`, `errata2_repaired_schur_complement`, `errata3_counterexample_iter1`, `errata3_repaired_dimensions` |
