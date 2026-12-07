# Energy-Efficient URLLC Service Provision via a Near-Space Information Network

> This formalization is of v6 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Puguang An, Peng Yang, Xianbin Cao, Kun Guo, Yue Gao, and Tony Q. S. Quek**, *"Energy-Efficient URLLC Service Provision via a Near-Space Information Network"*, `arXiv:2304.04163v6`.

## Formalization Notes

The notes below record seven mathematical statement discrepancies and minor notational conventions identified while formalizing
`main.tex` (*"Energy-Efficient URLLC Service Provision via a
Near-Space Information Network"*, `arXiv:2304.04163v6`), together with their compiling Lean 4
counterexamples and amended theorems inside `namespace Papers.arxiv_2304_04163`.

### 1. Invertibility of $\bm{\bar{H}}^{\mathrm{H}}\bm{\Theta}^{\mathrm{H}}\bm{A}(\bm{0})$ in the Pilot Matrix Formula (Appendix A, Eq. (45))

- **Source location (`arXiv:2304.04163v6`)**: Appendix A (*Pilot Matrix Design*), Eq. `(45)`:
  $$\bm{U}_0^{\mathrm{H}} = \bm{S}\bm{D}\bm{R}\left(\bm{\bar{H}}^{\mathrm{H}}\bm{\Theta}^{\mathrm{H}}\bm{A}(\bm{0})\right)^{-1}.$$
- **Mathematical note**: In Section II.B (Eq. `(3)`), the BS-HAP channel
  matrix $\bm{H} = \alpha \bm{a}_{\mathrm{RIS}}(\upsilon_{\mathrm{AoA}}) \bm{a}_{\mathrm{BS}}^{\mathrm{H}}(\upsilon_{\mathrm{AoD}}) \in \mathbb{C}^{N \times M}$
  is modeled as a rank-1 line-of-sight outer product (with $M = 32$ and $N = 128$ in Section V.A).
  Even when $M = N \ge 2$ and $\bm{\bar{H}}$ is taken to be this rank-1 matrix, the product
  $\bm{\bar{H}}^{\mathrm{H}}\bm{\Theta}^{\mathrm{H}}\bm{A}(\bm{0}) \in \mathbb{C}^{N \times N}$
  has rank at most $1 < N$ and determinant zero for every $N \ge 2$, so the matrix inverse in `(45)`
  does not exist unless $\bm{\bar{H}}$ is replaced by a full-rank square effective channel matrix.
- **Lean counterexample & amended theorem (`Papers/arxiv_2304_04163/ChannelEstimation.lean`)**:
  - Counterexamples for all $N \ge 2$: `Papers.arxiv_2304_04163.det_bsHapChannel_eq_zero`,
    `Papers.arxiv_2304_04163.det_bsHapChannel_mul_eq_zero`, and
    `Papers.arxiv_2304_04163.not_isUnit_det_bsHapChannel_mul`.
  - Amended statement under `IsUnit (Hbar.conjTranspose * Θ.conjTranspose * A0).det`:
    `Papers.arxiv_2304_04163.pilotConjTranspose_mul_eq` and
    `Papers.arxiv_2304_04163.pilotConjTranspose_mul_eq_pdftRp`.

### 2. Prefactor, Exponent, Conjugate, and Squared-Gain Placement in $\mathrm{SNR}_u$ Expansions (Section III.E, Eqs. (23)–(24))

- **Source location (`arXiv:2304.04163v6`)**: Section III.E (*Channel Enhancement via RIS Phase
  Alignment*), Eq. `(23)` and Eq. `(24)`:
  $$\mathrm{SNR}_u = \frac{P_b G}{\sigma_0^2}\left|\bm{h}^{\mathrm{H}}\bm{\Theta}\bm{H}\bm{v}\right|
    = \frac{\alpha P_b G}{\sigma_0^2}\left|\sum_{n=1}^N \sum_{l=1}^L \beta_l e^{j(\theta_n + 2\pi(n-1)\bar{d}_{\mathrm{RIS}}(\sin\omega_l - \sin\upsilon_{\mathrm{AoA}}))}\right|^2
    = \frac{\alpha P_b G}{\sigma_0^2}\left|\sum_{l=1}^L \beta_l r_l\right|^2,$$
  where $r_l \triangleq \left|\sum_{n=1}^N e^{j(\theta_n + 2\pi(n-1)\bar{d}_{\mathrm{RIS}}(\sin\omega_l - \sin\upsilon_{\mathrm{AoA}}))}\right|^2$.
- **Mathematical note**: Substituting the MRT precoder $\bm{v} = \bm{a}_{\mathrm{BS}}(\upsilon_{\mathrm{AoD}}) / \sqrt{M}$ into $\mathrm{SNR}_u = \frac{P_b G}{\sigma_0^2}|\bm{h}^{\mathrm{H}}\bm{\Theta}\bm{H}\bm{v}|^2$ yields three differences relative to `(23)` and `(24)`: (i) the middle expression omits the square on $|\bm{h}^{\mathrm{H}}\bm{\Theta}\bm{H}\bm{v}|$, (ii) the outer prefactor is $\frac{P_b G M |\alpha|^2}{\sigma_0^2}$ rather than $\frac{\alpha P_b G}{\sigma_0^2}$ (and $\beta_l$ is conjugated to $\beta_l^*$ because $\bm{h}^{\mathrm{H}}$ enters via Hermitian transpose), and (iii) in `(24)`, taking the squared modulus $r_l = |s_l|^2$ of the per-path array sum $s_l$ before forming $|\sum_l \beta_l r_l|^2$ differs from $|\sum_l \beta_l^* s_l|^2$ whenever $|s_l| \ne 1$ or the relative phases of $s_l$ matter.
- **Lean counterexamples & amended theorems (`Papers/arxiv_2304_04163/PhaseAlignment.lean`)**:
  - Concrete counterexamples: `Papers.arxiv_2304_04163.eq23_verbatim_rhs_ne_uavSnr` and
    `Papers.arxiv_2304_04163.eq24_verbatim_rhs_ne_uavSnr`.
  - Exact MRT $\mathrm{SNR}_u$ expansions and Dirichlet gain identities:
    `Papers.arxiv_2304_04163.uavSnr_mrtPrecoder_eq_double_sum`,
    `Papers.arxiv_2304_04163.uavSnr_mrtPrecoder_eq_sum_pathArraySum`, and
    `Papers.arxiv_2304_04163.norm_sq_pathArraySum_eq_dirichletGain`.

### 3. Reciprocal Slope Factor $\frac{1}{2\chi_u}$ vs. $\frac{\chi_u}{2}$ in the Piecewise Linear DEP Approximation (Section IV.A, Eq. (30))

- **Source location (`arXiv:2304.04163v6`)**: Section IV.A (*DEP Approximation*), Eq. `(30)`:
  $$\Omega(\mathrm{SNR}_u) = \begin{cases} 1, & \mathrm{SNR}_u \le \mathrm{SNR}_{\mathrm{low}} \\ 0, & \mathrm{SNR}_u \ge \mathrm{SNR}_{\mathrm{up}} \\ \frac{1}{2} - \frac{1}{2\chi_u}(\mathrm{SNR}_u - \gamma_u), & \text{otherwise} \end{cases}$$
  with $\mathrm{SNR}_{\mathrm{low}} = \gamma_u - \frac{1}{\chi_u}$ and
  $\mathrm{SNR}_{\mathrm{up}} = \gamma_u + \frac{1}{\chi_u}$.
- **Mathematical note**: For a linear branch connecting $(\mathrm{SNR}_{\mathrm{low}}, 1)$ to
  $(\mathrm{SNR}_{\mathrm{up}}, 0)$ across the interval
  $[\gamma_u - \frac{1}{\chi_u}, \gamma_u + \frac{1}{\chi_u}]$ of width $\frac{2}{\chi_u}$, the
  connecting slope is $-\frac{\chi_u}{2}$, giving
  $\frac{1}{2} - \frac{\chi_u}{2}(\mathrm{SNR}_u - \gamma_u)$. With $\chi_u$ placed in the
  denominator as $\frac{1}{2\chi_u}$, evaluating the middle expression at
  $\mathrm{SNR}_u = \mathrm{SNR}_{\mathrm{up}} = \gamma_u + \frac{1}{\chi_u}$ yields
  $\frac{1}{2} - \frac{1}{2\chi_u^2}$, which equals $0$ if and only if $\chi_u^2 = 1$.
- **Lean counterexample & amended theorem (`Papers/arxiv_2304_04163/DepApproximation.lean`)**:
  - Discrepancy characterization and counterexample at $\chi_u = 2$:
    `Papers.arxiv_2304_04163.omegaDepVerbatim`,
    `Papers.arxiv_2304_04163.verbatim_linear_branch_at_snrUp`,
    `Papers.arxiv_2304_04163.verbatim_linear_branch_at_snrUp_eq_zero_iff`, and
    `Papers.arxiv_2304_04163.verbatim_linear_branch_at_snrUp_counterexample`.
  - Continuous piecewise-linear interpolant with slope $-\chi_u / 2$:
    `Papers.arxiv_2304_04163.omegaDepApprox`, `Papers.arxiv_2304_04163.omegaDepApprox_snrLow`,
    `Papers.arxiv_2304_04163.omegaDepApprox_snrUp`, and
    `Papers.arxiv_2304_04163.continuous_omegaDepApprox`.

### 4. Omitted Factor $\frac{1}{2}$ in Expected DEP Integration by Parts and High-SNR Linearization (Section IV.A, Eqs. (31) & (33))

- **Source location (`arXiv:2304.04163v6`)**: Section IV.A (*DEP Approximation*), Eq. `(31)` and Eq. `(33)`:
  $$\int_0^\infty \Omega(\mathrm{SNR}_k) f_{\mathrm{SNR}_k}(x)\,\mathrm{d}x
    = \chi_k \int_{\gamma_k - 1/\chi_k}^{\gamma_k + 1/\chi_k} F_{\mathrm{SNR}_k}(x)\,\mathrm{d}x
    \approx \frac{2\gamma_k}{\overline{\mathrm{SNR}}_k}.$$
- **Mathematical note**: Integrating $\int_0^\infty \Omega(x) f_{\mathrm{SNR}_k}(x)\,\mathrm{d}x$
  by parts with $F_{\mathrm{SNR}_k}(0) = 0$ and the continuous slope
  $\Omega'(x) = -\frac{\chi_k}{2}$ on $(\mathrm{SNR}_{\mathrm{low}}, \mathrm{SNR}_{\mathrm{up}})$
  gives $\frac{\chi_k}{2} \int_{\gamma_k - 1/\chi_k}^{\gamma_k + 1/\chi_k} F_{\mathrm{SNR}_k}(x)\,\mathrm{d}x$,
  and substituting $F_{\mathrm{SNR}_k}(x) \approx x/\overline{\mathrm{SNR}}_k$ yields
  $\gamma_k / \overline{\mathrm{SNR}}_k$. Omitting the factor $\frac{1}{2}$ doubles the linearized
  high-SNR estimate to $2\gamma_k / \overline{\mathrm{SNR}}_k$ and allows the unhalved integral
  $\chi_k \int_{\gamma_k - 1/\chi_k}^{\gamma_k + 1/\chi_k} F_{\mathrm{SNR}_k}(x)\,\mathrm{d}x$ to
  exceed $1$ even on valid positive parameters with $0 < \mathrm{SNR}_{\mathrm{low}}$, whereas the
  true expectation $\mathbb{E}[\Omega(\mathrm{SNR}_k)]$ always lies in $[0, 1]$.
- **Lean counterexample & amended theorem (`Papers/arxiv_2304_04163/DepApproximation.lean`)**:
  - Counterexample exceeding $1$ at $\gamma_k = 3, \chi_k = 1, \overline{\mathrm{SNR}}_k = 1$:
    `Papers.arxiv_2304_04163.exists_verbatim_ibp_expSnrCdf_gt_one`.
  - Exact integration-by-parts identity, $[0, 1]$ bound, and corrected high-SNR linearization:
    `Papers.arxiv_2304_04163.integral_omegaDepApprox_expMeasure`,
    `Papers.arxiv_2304_04163.integral_omegaDepApprox_expMeasure_le_one`,
    `Papers.arxiv_2304_04163.half_mul_integral_linearized_expSnrCdf`,
    `Papers.arxiv_2304_04163.integral_omegaDepApprox_expMeasure_le_exactHighSnrExpectedDep`, and
    `Papers.arxiv_2304_04163.exactHighSnrExpectedDep` (while
    `Papers.arxiv_2304_04163.highSnrExpectedDep` and
    `Papers.arxiv_2304_04163.mul_integral_expSnrCdf_le_highSnrExpectedDep` capture Eq. `(33)` as
    used in Section IV.B.2).

### 5. Numerator-Dominance Condition for Case II Monotonicity in BS-Layer Power Control (Section IV.B.1 & Appendix D)

- **Source location (`arXiv:2304.04163v6`)**: Section IV.B.1, Lemma 2 (Eq. `(35)`, restated in
  Appendix D as Eq. `(61)`) and Appendix D (*Proof of Lemma 2*, Case II, Eq. `(62)`).
- **Mathematical note**: On the Case II interval
  $\mathrm{SNR}_{\mathrm{low}} < P_b \Delta B \le \mathrm{SNR}_{\mathrm{up}}$, each robot's energy
  efficiency takes the fractional affine form
  $$\eta_k(P_b) = \frac{A_k + B P_b}{P_b / P_B + \bar{p}_u},$$
  where $B = \frac{R_u \chi_u \Delta B}{2 \varepsilon_u^{\mathrm{th}}} > 0$ and
  $A_k = R_u\left(1 - \frac{1 + \chi_u\gamma_u}{2\varepsilon_u^{\mathrm{th}}}\right) + R_k(1 - \epsilon_k)$.
  In Appendix D, the proof argues heuristically that because the interval is narrow, the
  numerator varies faster than the denominator and $\eta_k(P_b)$ increases monotonically with $P_b$
  to $P_b(b_u) = \min\{P_B, \mathrm{SNR}_{\mathrm{up}}/\Delta B\}$. Algebraically, $\eta_k(P_b)$
  is non-decreasing on $(\mathrm{SNR}_{\mathrm{low}}/\Delta B, \mathrm{SNR}_{\mathrm{up}}/\Delta B]$
  if and only if the explicit numerator-dominance inequality $A_k \le B P_B \bar{p}_u$ holds; when
  $A_k > B P_B \bar{p}_u$ (for instance when $R_k$ is sufficiently large), $\eta_k(P_b)$ is strictly
  decreasing on Case II and an interior Case II power $P_b < \mathrm{SNR}_{\mathrm{up}}/\Delta B$
  achieves strictly larger energy efficiency. (For the Section V.A benchmark parameters
  $F_B = F_k = 80$, $100 \le b_u, b_k \le 1000$, and $\varepsilon_u^{\mathrm{th}} = 5 \times 10^{-5}$,
  $A_k < 0$ unconditionally, so numerator dominance holds automatically in that regime.)
- **Lean counterexample & amended theorems (`Papers/arxiv_2304_04163/BsLayerOptimization.lean`)**:
  - Necessary and sufficient monotonicity criterion, physical $N = M = 2$ Case II counterexample
    on `sysEnergyEfficiency` and `uavSnr`, and Section V.A benchmark numerator-dominance proof:
    `Papers.arxiv_2304_04163.fractionalAffineEE_le_iff`,
    `Papers.arxiv_2304_04163.fractionalAffineEE_le_iff_of_lt`,
    `Papers.arxiv_2304_04163.exists_case2_gt_optimalBsPower`, and
    `Papers.arxiv_2304_04163.benchmark_case2ConstTerm_neg`.
  - Repaired BS-layer global optimality directly on `sysEnergyEfficiency` and two-iteration
    convergence under the numerator-dominance hypothesis:
    `Papers.arxiv_2304_04163.bsLayerSysEE_le_at_optimalBsPower`,
    `Papers.arxiv_2304_04163.sysEnergyEfficiency_le_at_optimalBsPower`,
    `Papers.arxiv_2304_04163.sysEnergyEfficiency_uavSnr_le_at_optimalBsPower`, and
    `Papers.arxiv_2304_04163.bsAlternating_two_iterations_optimal`.

### 6. Omitted Threshold Factor $\varepsilon_k^{\mathrm{th}}$ in the UAV Power Control Hypograph Constraint (Section IV.B.2 & Appendix E)

- **Source location (`arXiv:2304.04163v6`)**: Section IV.B.2, Lemma 3 (Eq. `(39b)`),
  Algorithm 2 (Eq. `(40)`), and Appendix E (*Proof of Lemma 3*, Eq. `(72b)`):
  $$\frac{2\gamma_k \sigma_k^2}{|g_k^L|^2 \bar{p}_u P_U} \le 1 + \frac{R_u(1 - \epsilon_u) - y - \eta_{\mathrm{EE}}(\bar{p}_b + \bar{p}_u)}{R_k}.$$
- **Mathematical note**: In Section II.E and Appendix E (Eq. `(71a)`), the objective uses the normalized decoding error
  probability $\epsilon_k = \bar{\varepsilon}_k / \varepsilon_k^{\mathrm{th}}$, where
  $\bar{\varepsilon}_k = \frac{2\gamma_k \sigma_k^2}{|g_k^L|^2 \bar{p}_u P_U}$. Rearranging the
  hypograph inequality
  $y \le R_u(1 - \epsilon_u) + R_k(1 - \epsilon_k) - \eta_{\mathrm{EE}}(\bar{p}_b + \bar{p}_u)$ for
  $R_k > 0$ places the normalized quantity
  $\epsilon_k = \frac{2\gamma_k \sigma_k^2}{|g_k^L|^2 \bar{p}_u P_U \varepsilon_k^{\mathrm{th}}}$ on
  the left-hand side (matching constraints `(39c)` / `(71b)` right below it, which retain
  $\varepsilon_k^{\mathrm{th}}$ in the denominator). Omitting $\varepsilon_k^{\mathrm{th}}$ in the
  denominator alters the left-hand side whenever $\varepsilon_k^{\mathrm{th}} \ne 1$ (by a factor of
  $20{,}000$ at the Section V.A threshold $\varepsilon_k^{\mathrm{th}} = 5 \times 10^{-5}$).
- **Lean counterexample & amended theorems (`Papers/arxiv_2304_04163/ResourceOptimization.lean`)**:
  - Discrepancy characterization and benchmark counterexample at
    $\varepsilon_k^{\mathrm{th}} = 5 \times 10^{-5}$:
    `Papers.arxiv_2304_04163.normalizedHighSnrDep_eq_unnormalized_iff` and
    `Papers.arxiv_2304_04163.normalizedHighSnrDep_at_benchmark_eq`.
  - Repaired hypograph equivalence and Dinkelbach optimality directly on `sysEnergyEfficiency` for
    arbitrary $\varepsilon_k^{\mathrm{th}} > 0$:
    `Papers.arxiv_2304_04163.isUavHypographConstraint_iff`,
    `Papers.arxiv_2304_04163.forall_isUavHypographConstraint_iff_le_inf`, and
    `Papers.arxiv_2304_04163.uavSysEnergyEfficiency_dinkelbach_optimal_iff`.

### 7. Reversed Matrix Product Order in the Off-Grid Gradient Formula (Appendix B, Eq. (53))

- **Source location (`arXiv:2304.04163v6`)**: Appendix B (*Proof of Theorem 1*), Eq. `(53)`:
  $$\psi^{(i)}(\Delta \phi_n) = 2\mathrm{Re}\!\left(\bm{a}'(\hat{\omega}_n + \Delta\phi_n)^{\mathrm{H}}\bm{U}_0\bm{\bar{H}}\bm{\Theta}(\bm{U}_0\bm{\bar{H}}\bm{\Theta})^{\mathrm{H}}\bm{a}(\hat{\omega}_n + \Delta\phi_n)\right)\varphi_1^{(i)} + 2\mathrm{Re}\!\left(\bm{a}'(\hat{\omega}_n + \Delta\phi_n)^{\mathrm{H}}\bm{U}_0\bm{\bar{H}}\bm{\Theta}\bm{\varphi}_2^{(i)}\right),$$
  with $\bm{y}_{-n} = \bm{y} - (\bm{U}_0\bm{\bar{H}}\bm{\Theta})^{\mathrm{H}}\sum_{j \ne n}\bm{a}(\hat{\omega}_j + \Delta\phi_j)x_{B,j}^{\mathrm{post}}$.
- **Mathematical note**: Section III.C Eq. `(15)` defines
  the measurement matrix as
  $\bm{F}(\Delta\bm{\phi}) = \bm{U}_0^{\mathrm{H}}\bm{\bar{H}}^{\mathrm{H}}\bm{\Theta}^{\mathrm{H}}\bm{A}(\Delta\bm{\phi}) = (\bm{\Theta}\bm{\bar{H}}\bm{U}_0)^{\mathrm{H}}\bm{A}(\Delta\bm{\phi}) \in \mathbb{C}^{P \times N}$
  (`measurementMatrix_eq_conjTranspose_mul`). Note also that for $M \neq P$ and $N \neq M$, the
  product $\bm{U}_0\bm{\bar{H}}\bm{\Theta}$ is not dimensionally conformable ($\bm{U}_0 \in \mathbb{C}^{M \times P}$, $\bm{\bar{H}} \in \mathbb{C}^{N \times M}$, $\bm{\Theta} \in \mathbb{C}^{N \times N}$). Even when $M = N = P = 2$, differentiating `gaussianSurrogateObj` with respect to $\Delta\phi_n$ uses $\bm{W} = \bm{\Theta}\bm{\bar{H}}\bm{U}_0$, whereas the reversed product $\bm{W}_{\mathrm{rev}} = \bm{U}_0\bm{\bar{H}}\bm{\Theta}$ produces an incorrect gradient value.
- **Lean counterexample & amended theorem (`Papers/arxiv_2304_04163/OffGridAscent.lean`)**:
  - Concrete $M = N = P = 2$ counterexample on rank-1 LoS `bsHapChannel`, `risPhaseMatrix`, and
    invertible diagonal pilot matrix $\bm{U}_0 = \mathrm{diag}(2, 1)$ (showing true derivative $4\pi$
    versus reversed-order expression $2\pi \ne 4\pi$):
    `Papers.arxiv_2304_04163.appendixB_reversedMatrixOrder_counterexample`.
  - Exact `HasDerivAt` gradient theorem matching `measurementMatrix`:
    `Papers.arxiv_2304_04163.hasDerivAt_gaussianSurrogateObj_update` and
    `Papers.arxiv_2304_04163.hasDerivAt_gaussianSurrogateObj_measurementMatrix_update`.

### Minor Notational and Typographical Notes

- **BS blocklength subscript in Eqs. (36a) and (63a)**: In Section IV.B.1 Eq. `(36a)` and Appendix D Eq. `(63a)`, the denominator prints $P_b(b_B)/P_B$ with subscript $b_B$ rather than the BS blocklength decision variable $b_u$; the formalization evaluates $P_b(b_u)/P_B$ consistently with Eq. `(35)` (and Appendix D Eq. `(61)`) in `Papers.arxiv_2304_04163.bsLayerObj`.

## Source & Attribution

- **Title**: *Energy-Efficient URLLC Service Provision via a Near-Space Information Network*
- **Author(s)**: Puguang An, Peng Yang, Xianbin Cao, Kun Guo, Yue Gao, and Tony Q. S. Quek
- **Copyright**: Copyright © 2023 Puguang An, Peng Yang, Xianbin Cao, Kun Guo, Yue Gao, and Tony Q. S. Quek (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2304.04163 (`arXiv:2304.04163v6`, submitted 2023-04-09, metadata updated 2024-02-14); arXiv cs.IT, eess.SP, math.IT (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2304_04163/*.lean`) and companion `README.md` are an AI-generated mathematical formalization adapted from `arXiv:2304.04163v6`. Mathematical definitions, channel models, optimization formulations, algorithms, lemmas, and theorems from the preprint have been translated and formalized in Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Overview

All mathematical models, definitions, lemmas, theorems, and appendix derivations across Sections II–IV, the Section V.A benchmark parameter set and Section V.B.1 NMSE metric, and Appendices A–F of `main.tex` (`arXiv:2304.04163v6`) are formalized inside `namespace Papers.arxiv_2304_04163` using standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero additional axioms or conditional conjectures. Empirical simulation curves in Section V.B are numerical experiments outside the scope of theorem proving, while seven mathematical statement discrepancies identified in `arXiv:2304.04163v6` are recorded with compiling Lean counterexamples and amended statements in `## Formalization Notes`.

1. **System Model, Channel Models, and URLLC Decoding Error Probability (Section II — `SystemModel.lean`)**:
   - Uniform linear array (ULA) steering vectors $\bm{a}(\bar{d}, \upsilon) \in \mathbb{C}^d$, their unit pointwise magnitude and Euclidean norm squared $\|\bm{a}(\bar{d}, \upsilon)\|_2^2 = d$, and the unitary diagonal RIS phase shift matrix $\bm{\Theta} = \mathrm{diag}(e^{j\theta_1}, \dots, e^{j\theta_N}) \in \mathbb{C}^{N \times N}$.
   - The rank-1 line-of-sight BS-HAP channel matrix $\bm{H} = \alpha \bm{a}_{\mathrm{RIS}}(\upsilon_{\mathrm{AoA}}) \bm{a}_{\mathrm{BS}}^{\mathrm{H}}(\upsilon_{\mathrm{AoD}}) \in \mathbb{C}^{N \times M}$, the multipath HAP-UAV channel vector $\bm{h} = \sum_{l=1}^L \beta_l \bm{a}_{\mathrm{RIS}}(\omega_l) \in \mathbb{C}^N$, received signals, and instantaneous SNRs at the UAV and ground URLLC robots.
   - Finite-blocklength channel dispersion $V = 1 - (1 + \mathrm{SNR})^{-2}$, maximum achievable coding rate (`marRate`) and URLLC decoding error probability (`urllcDep`) modeled directly via canonical `ProbabilityTheory.gaussianQ` and `(ProbabilityTheory.gaussianReal 0 1).quantile`, exact equivalence `codingRate_eq_marRate_iff_urllcDep_eq`, two-hop decode-and-forward error probability $\varepsilon = (1 - \varepsilon_u)\varepsilon_k + \varepsilon_u < \varepsilon_k + \varepsilon_u$, and the max-min energy efficiency problem with benchmark non-vacuity (`exists_isFeasibleJointResource_benchmark`).
2. **Off-Grid Sparse Channel Estimation and Recurrent-OAMP (Section III.A–III.D, Section V.B.1, Appendix A — `ChannelEstimation.lean`)**:
   - Exact representation of any $L$-path HAP-UAV channel ($L \le N$) via the off-grid steering matrix $\bm{A}(\Delta\bm{\phi})$ and an $L$-sparse angular vector $\bm{x} \in \mathbb{C}^N$.
   - Bernoulli-Gaussian sparse channel priors and complex Gaussian densities bridged directly to `TauCeti.Probability.properComplexGaussianPDFReal` and `TauCeti.Probability.properComplexGaussianMeasure`, compressed-sensing measurements $\bm{y} = \bm{F}(\Delta\bm{\phi})\bm{x} + \bm{n}_e$, and partial DFT random permutation (`pdftRpMatrix`) pilot design constructed from `Matrix.dftMatrix` and `Matrix.permutationUnitary`, plus exact $N \ge 2$ rank-1 LoS singularity theorems for $\bm{\bar{H}}$.
   - Recurrent-OAMP Module A (LMMSE update, matrix trace variance reduction, extrinsic Gaussian density factorization, and `extrinsicVar_lmmsePostVar_pos` variance positivity guard) and Module B (Bernoulli-Gaussian posterior normalizer, mean, and variance derived from Gaussian moments in both `Fin 1` and arbitrary `Fin N`), explicit Algorithm 1 initialization and inner loop `roampInnerLoop` ($I_c^{\max} = 50$), and the normalized mean square error (`nmse`).
3. **Off-Grid Majorization-Minimization and Surrogate Expectation (Section III.D Theorem 1 & Appendix B Eqs. (46)–(52) — `OffGridMM.lean`)**:
   - General measure-theoretic MM surrogate `mmSurrogate` over arbitrary measurable latent spaces $(X, \mu)$, proofs of exact Kullback-Leibler minorization `mmSurrogate_eq_log_sub_klDiv` via `InformationTheory.klDiv` and Gibbs' inequality, tangency `mmSurrogate_self`, multivariate/scalar derivative matching (`mmSurrogate_fderiv_eq_log_marginalLikelihood_fderiv`, `mmSurrogate_deriv_eq_log_marginalLikelihood_deriv`), and non-vacuity witness `exists_mmSurrogate_gaussian_joint_witness` on complex Gaussian Lebesgue space.
   - Exact Gaussian posterior expectation `integral_gaussianSurrogate_eq_gaussianSurrogateObj` against `TauCeti.Probability.properComplexGaussianMeasure`, Frobenius trace identity `trace_mul_conjTranspose_re`, the Radon-Nikodym approximate MM surrogate `bgApproxMmSurrogate` directly on the singular Bernoulli-Gaussian mixture prior `bgPriorMeasure` (`bgJointMeasure`) with unconditional cross-entropy integrability `integrable_bgPrior_crossEntropy` and Eq. (52) decomposition `bgApproxMmSurrogate_eq_const_add_gaussianSurrogateObj` / `bgApproxMmSurrogate_le_iff_gaussianSurrogateObj_le`, plus the Lebesgue-density specialization `approxMmSurrogate_eq_const_add_gaussianSurrogateObj`.
4. **Off-Grid Gradient Ascent and Outer R-OAMP Loop (Appendix B Eqs. (53)–(54) & Algorithm 1 — `OffGridAscent.lean`)**:
   - Exact coordinatewise `HasDerivAt` gradient computation `hasDerivAt_gaussianSurrogateObj_update` and `hasDerivAt_gaussianSurrogateObj_measurementMatrix_update` for Eq. (53), plus the concrete $M = N = P = 2$ counterexample `appendixB_reversedMatrixOrder_counterexample` for the reversed product $\bm{U}_0\bm{\bar{H}}\bm{\Theta}$ printed in Eq. (53).
   - Directional gradient-ascent updates (`offGridGradAscentUpdate`, Eq. (54)), exact directional derivatives on `gaussianSurrogateObj`, `bgApproxMmSurrogate`, and `approxMmSurrogate`, strict positive-stepsize ascent guarantees (`exists_pos_gaussianSurrogateObj_lt_offGridGradAscentUpdate`, `exists_pos_bgApproxMmSurrogate_lt_offGridGradAscentUpdate`, `exists_pos_approxMmSurrogate_lt_offGridGradAscentUpdate`), and the full outer R-OAMP loop (`roampOuterStep`, `roampOuterLoop`, `roampEstimatedChannel`, `roampEstimatedChannel_one_witness`).
5. **Channel Enhancement via Beamforming and RIS Phase Alignment (Section III.E & Appendix C — `PhaseAlignment.lean`)**:
   - Lemma 1 and Appendix C: rank-1 structure of $\bm{\Lambda}^{\mathrm{H}}\bm{\Lambda}$, exact eigenvector verification (`hasEigenvector_conjTranspose_mul_cascadedChannelMat_mrtPrecoder`) and Rayleigh-Ritz quotient optimality (`rayleighQuotient_cascadedChannelMat_bsHapChannel_le_mrtPrecoder`) proving that MRT precoding $\bm{v} = \bm{a}_{\mathrm{BS}}(\upsilon_{\mathrm{AoD}}) / \|\bm{a}_{\mathrm{BS}}(\upsilon_{\mathrm{AoD}})\|_2$ maximizes $\mathrm{SNR}_u$, and double-sum SNR expansions showing $\upsilon_{\mathrm{AoD}}$-independence (alongside counterexamples to Eqs. (23)–(24)).
   - Coherent RIS phase shifts wrapped modulo $2\pi$ (`feasibleAlignedPhaseShift`) satisfying `IsFeasibleRisPhase` (`[0, 2\pi)`) with invariant reflection matrix `risPhaseMatrix`, closed-form Dirichlet kernel identity `norm_sq_pathArraySum_eq_dirichletGain`, coherent array gain $N^2$ and `uavSnr` optimality (`uavSnr_mrtPrecoder_feasibleAligned_le`), first-order Taylor derivative of $\Delta\psi_l(l_0) = \sin \omega_l - \sin \omega_{l_0}$, and equivalence between the RIS linear program and weighted $L^1$ phase alignment (`exists_isMinOn_risLpObjective`).
6. **DEP Approximation and Expected Rayleigh-Fading UtG DEP (Section IV.A — `DepApproximation.lean`)**:
   - Exact Q-function derivative at the Shannon threshold (`hasDerivAt_urllcDep_shannonThreshold` via `ProbabilityTheory.hasDerivAt_gaussianQ`), continuous piecewise-linear DEP approximation `omegaDepApprox` with slope $-\chi/2$ (and discontinuity analysis for verbatim `omegaDepVerbatim`).
   - Rayleigh-fading UtG SNR pushforward law `hasLaw_robotSnr_of_stdComplexGaussian` from `ProbabilityTheory.stdComplexGaussianMeasure` to `ProbabilityTheory.expMeasure`, exact integration by parts `integral_omegaDepApprox_expMeasure` yielding factor $\chi/2$ (with counterexample `exists_verbatim_ibp_expSnrCdf_gt_one` when $1/2$ is omitted), and high-SNR linearized expected DEP bounds.
7. **BS-Layer Optimization and Lemma 2 (Section IV.B.1 & Appendix D — `BsLayerOptimization.lean`)**:
   - Case I and Case II power control optimality (`optimalBsPower`), exact necessary and sufficient numerator-dominance criterion $A_k \le B P_B \bar{p}_u$ (`fractionalAffineEE_le_iff`), global `sysEnergyEfficiency` optimality (`sysEnergyEfficiency_le_at_optimalBsPower`, `sysEnergyEfficiency_uavSnr_le_at_optimalBsPower`), concrete two-iteration alternating convergence over `bsFeasibleBlocklengths` and deterministic `bsLayerArgmax` (`bsAlternating_two_iterations_optimal`), physical $N = M = 2$ Case II counterexample (`exists_case2_gt_optimalBsPower`), and benchmark witness + numerator-dominance verification (`benchmark_case2ConstTerm_neg`, `exists_bsAlternating_benchmark_witness`).
8. **UAV-Layer Power Control and Lemma 3 (Section IV.B.2-a & Appendix E — `ResourceOptimization.lean`)**:
   - Lemma 3, Algorithm 2, and Appendix E: Dinkelbach max-min fractional programming equivalence (`dinkelbach_optimal_iff`) bridged through `Optimization.Dinkelbach`, constructive feasibility lower bound `uavMinFeasiblePower` and exact subproblem solver `uavDinkelbachExactStep`, monotone & globally convergent Algorithm 2 iteration sequence (`uavDinkelbachIter`, `uavDinkelbachStopIdx`, `uavDinkelbachRun`, `uavDinkelbachRun_stop_spec` enforcing $|y^{(r+1)} - y^{(r)}| \le \Delta_r$, `monotone_uavDinkelbachIter`, `uavDinkelbachIter_y_eq_zero_optimal`, `tendsto_uavDinkelbachIter`), hypograph and rotated quadratic cone (RQCP) equivalences (`forall_isUavHypographConstraint_iff_le_inf`, `isUavHypographConstraint_iff_clearedRotatedCone`), direct specialization onto `sysEnergyEfficiency` (`uavSysEnergyEfficiency_dinkelbach_optimal_iff`), normalized vs. unnormalized DEP discrepancy analysis, and Section V.A benchmark optimality & monotone convergence (`exists_uavDinkelbach_benchmark_optimal`, `monotone_uavDinkelbachIter_benchmark`).
9. **Parallel UAV Blocklength Optimization (Section IV.B.2-b — `UavBlocklength.lean`)**:
   - Abstract parallel max-min decomposition (`uavBlocklength_parallel_max_min_eq`) instantiated onto the concrete Eq. (41) per-robot throughput objective `uavBlocklengthRobotObj` and finite feasible search domain `uavFeasibleBlocklengths`, equivalence with `sysEnergyEfficiency` (`sysEnergyEfficiency_eq_add_inf_uavBlocklengthRobotObj`), parallel optimality theorem `uavBlocklength_parallel_eq41`, strict antitonicity `strictAntiOn_highSnrExpectedDep_blocklength`, and Section V.A benchmark non-vacuity (`benchmark_highSnrDep_lt`, `exists_uavBlocklength_parallel_benchmark`).
10. **Joint PTPB Algorithm 3 and Complexity Analysis (Section IV.C & Appendix F — `PtpbAlgorithm.lean`)**:
   - End-to-end composition `ptpbRun` of R-OAMP channel estimation (`roampOuterLoop`), MRT beamforming, sparse-iterate multipath extraction (`roampActiveSupport`, `roampActiveGains`, `roampActiveAngles`, proved equal to `offGridChannelVec` via `hapUavChannel_roampActiveGains_angles`) fed directly into RIS LP phase alignment (`roampRisLpOptimalAngle`, `risLpOptimalAngle`), $I_{\max} \ge 2$ BS-layer alternating steps (`bsAlternatingStep_iterate_eq_two`, default `ptpbDefaultMaxI = 10`), and $c_{\max}$ outer UAV-layer iterations (`ptpbUavStep`, `ptpbUavLoop`, default `ptpbDefaultMaxC = 100`) driven by constructive `uavDinkelbachRun` updates (`uavDinkelbachDefaultTol`, `uavDinkelbachDefaultMaxIter = 50`) and parallel `bsLayerArgmax` blocklength search, with outer monotonicity `monotone_ptpbUavLoop`, joint optimality theorem `ptpb_bsFeasible_and_uavBlocklengthOptimal`, Section V.A benchmark witness `exists_ptpb_benchmark_optimal`, and Appendix F worst-case complexity formulas (`rOampComplexity`..`ptpbTotalComplexity`).

## Section-to-Module Mapping

| Paper Section (`arXiv:2304.04163v6`) | Lean Module | Key Declarations (`namespace Papers.arxiv_2304_04163`) |
|:--- |:--- |:--- |
| Section II (System Model, Channels, URLLC DEP, Problem Formulation) | `Papers/arxiv_2304_04163/SystemModel.lean` | `ulaSteeringVec`, `risPhaseMatrix`, `bsHapChannel`, `hapUavChannel`, `uavSnr`, `robotSnr`, `channelDispersion`, `marRate`, `urllcDep`, `codingRate_eq_marRate_iff_urllcDep_eq`, `overallDep`, `robotEnergyEfficiency`, `sysEnergyEfficiency`, `IsFeasibleJointResource`, `exists_isFeasibleJointResource_benchmark` |
| Section III.A–III.D, Section V.B.1 & Appendix A (Off-Grid Estimation, pDFT-RP, R-OAMP) | `Papers/arxiv_2304_04163/ChannelEstimation.lean` | `offGridSteeringMatrix`, `offGridChannelVec`, `exists_offGridChannelVec_eq_hapUavChannel`, `vecComplexGaussianPdf_eq_properComplexGaussianPDFReal`, `pdftRpMatrix`, `pilotConjTranspose_mul_eq`, `det_bsHapChannel_mul_eq_zero`, `lmmsePostMean`, `lmmsePostVar`, `extrinsicVar_lmmsePostVar_pos`, `integral_bgPostDensity_eq_bgPostMean_fin`, `roampInnerLoop`, `nmse` |
| Section III.D Theorem 1 & Appendix B Eqs. (46)–(52) (MM Surrogate & Posterior Expectation) | `Papers/arxiv_2304_04163/OffGridMM.lean` | `marginalLikelihood`, `posteriorMeasure`, `mmSurrogate`, `mmSurrogate_self`, `mmSurrogate_eq_log_sub_klDiv`, `mmSurrogate_le_log_marginalLikelihood`, `mmSurrogate_fderiv_eq_log_marginalLikelihood_fderiv`, `exists_mmSurrogate_gaussian_joint_witness`, `gaussianSurrogateObj`, `trace_mul_conjTranspose_re`, `integral_gaussianSurrogate_eq_gaussianSurrogateObj`, `bgMarginalPriorMeasure`, `bgPriorMeasure`, `bgJointMeasure`, `bgApproxMmSurrogate`, `integrable_bgPrior_crossEntropy`, `bgApproxMmSurrogate_eq_const_add_gaussianSurrogateObj`, `bgApproxMmSurrogate_le_iff_gaussianSurrogateObj_le` |
| Appendix B Eqs. (53)–(54) & Algorithm 1 Outer Loop (Off-Grid Gradient Ascent) | `Papers/arxiv_2304_04163/OffGridAscent.lean` | `ulaSteeringDeriv`, `offGridGradVec`, `hasDerivAt_gaussianSurrogateObj_update`, `hasDerivAt_gaussianSurrogateObj_measurementMatrix_update`, `appendixB_reversedMatrixOrder_counterexample`, `offGridGradAscentUpdate`, `hasDerivAt_gaussianSurrogateObj_gradAscent`, `hasDerivAt_bgApproxMmSurrogate_gradAscent`, `exists_pos_bgApproxMmSurrogate_lt_offGridGradAscentUpdate`, `hasDerivAt_approxMmSurrogate_gradAscent`, `roampOuterLoop`, `roampEstimatedChannel`, `roampEstimatedChannel_one_witness` |
| Section III.E & Appendix C (Lemma 1 MRT Beamforming & RIS Phase Alignment) | `Papers/arxiv_2304_04163/PhaseAlignment.lean` | `mrtPrecoder`, `hasEigenvector_conjTranspose_mul_cascadedChannelMat_mrtPrecoder`, `rayleighQuotient_cascadedChannelMat_bsHapChannel_le_mrtPrecoder`, `uavSnr_le_uavSnr_mrtPrecoder`, `uavSnr_mrtPrecoder_eq_double_sum`, `feasibleAlignedPhaseShift`, `isFeasibleRisPhase_feasibleAlignedPhaseShift`, `norm_sq_pathArraySum_eq_dirichletGain`, `uavSnr_mrtPrecoder_feasibleAligned_le`, `exists_isMinOn_risLpObjective` |
| Section IV.A (Piecewise Linear DEP Approximation & Rayleigh UtG Expected DEP) | `Papers/arxiv_2304_04163/DepApproximation.lean` | `shannonThreshold`, `depSlopeParam`, `hasDerivAt_urllcDep_shannonThreshold`, `omegaDepApprox`, `continuous_omegaDepApprox`, `expSnrCdf`, `cdf_expMeasure_inv_eq_expSnrCdf`, `hasLaw_robotSnr_of_stdComplexGaussian`, `integral_omegaDepApprox_expMeasure`, `exists_verbatim_ibp_expSnrCdf_gt_one`, `exactHighSnrExpectedDep`, `highSnrExpectedDep`, `integral_omegaDepApprox_expMeasure_le_exactHighSnrExpectedDep`, `mul_integral_expSnrCdf_le_highSnrExpectedDep` |
| Section IV.B.1 & Appendix D (Lemma 2 BS-Layer Power & Blocklength Optimization) | `Papers/arxiv_2304_04163/BsLayerOptimization.lean` | `optimalBsPower`, `case1_sysEE_le_at_optimalBsPower`, `fractionalAffineEE_le_iff`, `sysEnergyEfficiency_le_at_optimalBsPower`, `bsLayerObj`, `bsLayerPowerPolicy`, `bsFeasibleBlocklengths`, `bsLayerArgmax`, `bsAlternatingStep`, `bsAlternating_two_iterations_optimal`, `exists_case2_gt_optimalBsPower`, `benchmark_case2ConstTerm_neg`, `exists_bsAlternating_benchmark_witness` |
| Section IV.B.2-a & Appendix E (Lemma 3 UAV-Layer Dinkelbach Power Control & RQCP) | `Papers/arxiv_2304_04163/ResourceOptimization.lean` | `dinkelbach_optimal_iff`, `dinkelbach_step_sub_eq`, `isUavHypographConstraint_iff_clearedRotatedCone`, `forall_isUavHypographConstraint_iff_le_inf`, `uavSysEnergyEfficiency_dinkelbach_optimal_iff`, `uavMinFeasiblePower`, `uavDinkelbachExactStep`, `uavDinkelbachIter`, `monotone_uavDinkelbachIter`, `uavDinkelbachIter_y_eq_zero_optimal`, `tendsto_uavDinkelbachIter`, `uavDinkelbachStopIdx`, `uavDinkelbachRun`, `uavDinkelbachRun_stop_spec`, `exists_uavDinkelbach_benchmark_optimal`, `monotone_uavDinkelbachIter_benchmark` |
| Section IV.B.2-b Eqs. (41)–(42) (Parallel UAV Blocklength Optimization) | `Papers/arxiv_2304_04163/UavBlocklength.lean` | `uavBlocklength_parallel_max_min_eq`, `uavBlocklengthRobotObj`, `uavFeasibleBlocklengths`, `sysEnergyEfficiency_eq_add_inf_uavBlocklengthRobotObj`, `uavBlocklength_parallel_eq41`, `strictAntiOn_highSnrExpectedDep_blocklength`, `benchmark_highSnrDep_lt`, `exists_uavBlocklength_parallel_benchmark` |
| Section IV.C & Appendix F (Algorithm 3 Joint PTPB & Worst-Case Complexity) | `Papers/arxiv_2304_04163/PtpbAlgorithm.lean` | `risLpOptimalAngle`, `roampActiveSupport`, `roampActivePathCount`, `roampActiveGains`, `roampActiveAngles`, `hapUavChannel_roampActiveGains_angles`, `roampRisLpOptimalAngle`, `ptpbDefaultMaxC`, `ptpbDefaultMaxI`, `bsAlternatingStep_iterate_eq_two`, `ptpbUavStep`, `ptpbUavLoop`, `monotone_ptpbUavLoop`, `ptpbRun`, `ptpb_bsFeasible_and_uavBlocklengthOptimal`, `exists_ptpb_benchmark_optimal`, `rOampComplexity`, `risLpComplexity`, `bsLayerComplexity`, `uavLayerComplexity`, `ptpbTotalComplexity` |
