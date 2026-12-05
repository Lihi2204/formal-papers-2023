# Formalization of `arXiv:2307.09030v1`: Whitham Approach to Certain Large Fluctuation Problems in Statistical Mechanics

## Formalization Notes

This note records sign, factor, domain, and typographical discrepancies identified in `WhithamArxiv2.tex` (`arXiv:2307.09030v1`, Eldad Bettelheim, *Whitham Approach to Certain Large Fluctuation Problems in Statistical Mechanics*) while constructing machine-checked proofs in `Papers/arxiv-2307.09030/`. Each item below pairs the printed expression with the repaired expression used in the formalization and cites the standard-Lean-axioms counterexample or bridge theorem verifying the mismatch.

### Section 1 & Section 4: Delta-Function Terminal Boundary Normalization

1. **Eq. `(1.3)` (`WhithamArxiv2.tex:96`, `arXiv:2307.09030v1`) vs. Section 4.1 (`WhithamArxiv2.tex:239`) — Prefactor `-8` on `p(x, 1)`**:
   - **Printed**: Eq. `(1.3)` writes $p(x, 1) = \Lambda \delta(x)$, whereas Section 4.1 (line 239) writes $p(x, 1) = -8\Lambda \delta(x)$ so that $U_{12} = -p/8 = \Lambda \delta(x)$.
   - **Formalization**: Rescaling $\Lambda \mapsto -8\Lambda$ reconciles both normalizations; with $p(x, 1) = -8\Lambda \delta(x)$, $U_{12} = \Lambda \delta(x)$ in Eq. `(4.10)`.
   - **Witness**: `Papers.«arxiv-2307.09030».printed_eq1_3_vs_sec4_delta_counterexample` (`MadelungWhitham.lean`).

### Section 3: Lax Pair and Scattering Matrix

2. **Eq. `(3.1)` (`WhithamArxiv2.tex:153`, `arXiv:2307.09030v1`) — `(2, 1)` entry of `V(k)`**:
   - **Printed**: $V_{21}(k) = p' + i k p$.
   - **Formalization**: With $U(k) = \begin{pmatrix}-i k/2 & -p/8 \\ q & i k/2\end{pmatrix}$ and $V_{12}(k) = (p' - i k p)/8$, zero curvature $\partial_t U - \partial_x V + [U, V] = 0$ uniquely forces $V_{21}(k) = q' + i k q$.
   - **Witness**: `Papers.«arxiv-2307.09030».printed_laxV_entry21_counterexample` (`InverseScatteringLax.lean`), using the exact complex NLS solution $(q, p) = (e^{-t/2}, -2 e^{t/2})$ at $(k, x, t) = (1, 0, 0)$.

3. **Line 176 (`WhithamArxiv2.tex:176`, `arXiv:2307.09030v1`) — Time-evolution exponent in `T(k, t)`**:
   - **Printed**: Forward-time evolution matrix written as $e^{\sigma_z k^2 / t}$.
   - **Formalization**: Consistent with the preceding sentence and the off-diagonal evolution $b(k, t) = e^{-k^2 t} b(k, 0)$, $\tilde{b}(k, t) = e^{k^2 t} \tilde{b}(k, 0)$, the matrix is $e^{\sigma_z k^2 t / 2}$.
   - **Witness**: `Papers.«arxiv-2307.09030».printed_line176_scattering_exp_counterexample` (`InverseScatteringLax.lean`).

4. **Line 177 (`WhithamArxiv2.tex:177`, `arXiv:2307.09030v1`) — Sign in scattering determinant `det T(k)`**:
   - **Printed**: $\det T(k) = a_+ a_- + b \tilde{b} = 1$.
   - **Formalization**: For $T = \begin{pmatrix} a_+ & \tilde{b} \\ b & a_- \end{pmatrix}$, the determinant is $\det T(k) = a_+ a_- - b \tilde{b} = 1$ (confirmed also by line 310, which writes $a_+ a_- - b \tilde{b} = 1$).
   - **Witness**: `Papers.«arxiv-2307.09030».printed_detT_sign_counterexample_unimodular` (`InverseScatteringLax.lean`) and `Papers.«arxiv-2307.09030».printed_detT_sign_counterexample` (`InverseScatteringRH.lean`), evaluated on $q = \mathbf{1}_{[-1, 1]}$ at $k = 0, \Lambda = 1$, where $T = \begin{pmatrix} 2 & 1 \\ 3 & 2 \end{pmatrix}$ has $\det T = 1$ while $a_+ a_- + b \tilde{b} = 7 \neq 1$.

### Section 4: Riemann–Hilbert Formulation

5. **Eq. `(4.1)` (`WhithamArxiv2.tex:181`, `arXiv:2307.09030v1`) — Boundary condition `P(x, x; k)`**:
   - **Printed**: $P(x, x; k) = \mathrm{diag}(e^{i k x / 2}, e^{-i k x / 2})$.
   - **Formalization**: To satisfy the group law $P(x, y; k) P(y, z; k) = P(x, z; k)$ (Eq. `(4.2)`) for invertible $P$, the diagonal boundary condition must be $P(x, x; k) = \mathds{1}$.
   - **Witness**: `Papers.«arxiv-2307.09030».printed_eq4_1_group_counterexample` (`InverseScatteringLax.lean`).

6. **Eq. `(4.3)` (`WhithamArxiv2.tex:188–192`, `arXiv:2307.09030v1`) — Phase factors in scattering limit `T(k)`**:
   - **Printed**: $T(k) \equiv \lim_{y, -x \to \infty} \mathrm{diag}(e^{-i k x / 2}, e^{i k x / 2}) P(x, y; k) \mathrm{diag}(e^{-i k y / 2}, e^{i k x / 2})$.
   - **Formalization**: Matching $P(x, y; k) \sim e^{-\sigma_z i k (x - y)/2}$ for free propagation requires $\mathrm{diag}(e^{i k x / 2}, e^{-i k x / 2}) P(x, y; k) \mathrm{diag}(e^{-i k y / 2}, e^{i k y / 2})$ as $x \to +\infty, y \to -\infty$.
   - **Witness**: `Papers.«arxiv-2307.09030».printed_eq4_3_limit_counterexample` (`InverseScatteringLax.lean`).

7. **Eqs. `(4.6)` & `(4.8)` (`WhithamArxiv2.tex:201, 210`, `arXiv:2307.09030v1`) — Order of `P^±` / `T` and sign of `G_{21}`**:
   - **Printed**: $P^+ = P^- T$ (Eq. `(4.6)`) and $G_{21} = +b / a_+$ in $G = \begin{pmatrix} 1 & \tilde{b}/a_- \\ b/a_+ & 1/(a_+ a_-) \end{pmatrix}$ (Eq. `(4.8)`).
   - **Formalization**: Under the printed definitions of $P^\pm$ (Eqs. `(4.4)`–`(4.5)`) and $G_\pm$ (Eq. `(4.8)`), $P^- = P^+ T$ and $G_- = G_+ G$ holds with $G_{21} = -b / a_+$.
   - **Witness**: `Papers.«arxiv-2307.09030».printed_eq4_8_jumpG_sign_counterexample` (`InverseScatteringLax.lean`) on $T = \begin{pmatrix} 2 & 1 \\ 3 & 2 \end{pmatrix}$.

8. **Eq. `(4.9)` (`WhithamArxiv2.tex:232`, `arXiv:2307.09030v1`) — Off-diagonal entries of `∂_x G_± G_±^{-1}`**:
   - **Printed**: $\partial_x G_\pm G_\pm^{-1} = \begin{pmatrix} -i k/2 & -p \\ q/8 & i k/2 \end{pmatrix}$.
   - **Formalization**: Because $\partial_x G_\pm G_\pm^{-1} = U(k)$ (Eq. `(3.1)`), the off-diagonal factors are $-p/8$ and $q$, matching $U(k) = \begin{pmatrix} -i k/2 & -p/8 \\ q & i k/2 \end{pmatrix}$.
   - **Witness**: `Papers.«arxiv-2307.09030».printed_eq4_9_xderiv_counterexample` (`InverseScatteringRH.lean`) at $q = 8, p = 8, k = 0$.

9. **Eqs. `(4.8)`, `(4.15)`–`(4.17)` & RH conditions (`WhithamArxiv2.tex:225–227, 278–301`, `arXiv:2307.09030v1`) — Non-vanishing $a_\pm \neq 0$ and Stolz-sector decay guards for $G_\pm$**:
   - **Printed**: Lines 225–227 and 301 assert unconditionally that $G_\pm$ are analytic in the upper/lower half-planes and satisfy $G_\pm(z) \to \mathds{1} + O(1/z)$ as $z \to \infty$ in the half-planes, while Eq. `(4.15)` writes $(a_+ a_-)^{-1}$ and $\log a_-$ without non-vanishing assumptions.
   - **Formalization**: Holomorphy of `mftGPlus1Fun` and `mftGMinus1Fun` holds on the non-soliton loci $\{z : 0 < \operatorname{Im} z \land a_+(z) \neq 0\}$ and $\{z : \operatorname{Im} z < 0 \land a_-(z) \neq 0\}$ (`mftGPlus1Fun_differentiableOn_uhp`, `mftGMinus1Fun_differentiableOn_lhp`, with small-coupling sufficiency $\|\Lambda\| \int |q| < 1$ proved in `mftAPlus_ne_zero_of_norm_mul_integral_lt_one` / `mftAMinus_ne_zero_of_norm_mul_integral_lt_one` and box witness `mft_box_witness_nonvanishing_and_factorization`). Furthermore, while `G_+(x; z) = 1 + O(1/z)` holds on the full closed UHP for $x > 0$ (`mftGPlus1_asymptotics_pos_x`) and `G_-(x; z) = 1 + O(1/z)` holds on the full closed LHP for $x < 0$ (`mftGMinus1_asymptotics_neg_x`), the opposite-sign regimes ($x < 0$ in UHP, $x > 0$ in LHP) carry $\exp(-i z x)$, which oscillates on $\operatorname{Im} z = 0$ and decays as $O(1/\|z\|)$ on every non-tangential (Stolz) sector $c\|z\| \le \pm\operatorname{Im} z$ ($0 < c$), proved in `mftGPlus1_asymptotics_neg_x_sector` and `mftGMinus1_asymptotics_pos_x_sector` (`InverseScatteringRH.lean`).

### Section 5: Steepest Descent, Hodograph Equations, and Genus-0 Compatibility

10. **Eq. `(5.1)` (`WhithamArxiv2.tex:312`, `arXiv:2307.09030v1`) — Missing logarithm on `a_±(k)`**:
    - **Printed**: $a_\pm(k) = \mp \int \frac{\log(1 + \Lambda b(\mu, 1))}{k \pm i 0^+ - \mu} \frac{d\mu}{2\pi i}$.
    - **Formalization**: $\log a_\pm(k) = \mp \int \frac{\log(1 + \Lambda b(\mu, 1))}{k \pm i 0^+ - \mu} \frac{d\mu}{2\pi i}$ (consistent with Eq. `(5.3)`).
    - **Witness**: `Papers.«arxiv-2307.09030».printed_eq5_1_missing_log_counterexample` (`SteepestDescentWhitham.lean`).

11. **Eq. `(5.5)` (`WhithamArxiv2.tex:332–333`, `arXiv:2307.09030v1`) — Saddle-point sign `x = -i (log a_±)'(k^*(x))`**:
    - **Printed**: $x = -i \log' a_\pm(k^*(x))$.
    - **Formalization**: For $\Phi(x) = x k^*(x) - i \log a_\pm(k^*(x))$ to satisfy the Legendre derivative $\Phi'(x) = k^*(x)$ (line 338), the stationary-phase equation requires $x = +i (\log a_\pm)'(k^*(x))$.
    - **Witness**: `Papers.«arxiv-2307.09030».printed_eq5_4_sign_counterexample` (`SteepestDescentWhitham.lean`).

12. **Eq. `(5.11)` (`WhithamArxiv2.tex:376–377`, `arXiv:2307.09030v1`) — Sign of `log a_-(k)` in `i h(k)`**:
    - **Printed**: $i h(k) = i k x - \log(a_-(k)) - g_+(k) - g_-(k) - \log \Lambda$.
    - **Formalization**: Conjugating $G$ by $\mathrm{diag}(e^{g_+}, e^{-g_+})$ and $\mathrm{diag}(e^{-g_-}, e^{g_-})$ (Eqs. `(5.8)`–`(5.9)`) yields $(1,2)$-entry $\Lambda e^{-i k x - \log a_- + g_+ + g_-} = e^{-i h(k)}$ only with $+\log(a_-(k))$: $i h(k) = i k x + \log(a_-(k)) - g_+(k) - g_-(k) - \log \Lambda$ (at $t = 1$).
    - **Witness**: `Papers.«arxiv-2307.09030».printed_eq5_9_sign_counterexample` (`SteepestDescentWhitham.lean`).

13. **Eq. `(5.27)` (`WhithamArxiv2.tex:480–481`, `arXiv:2307.09030v1`) — Sign of the second hodograph integral**:
    - **Printed**: $\rho(t - 1) = +i \sigma \int_S \frac{(\mu - i v/2) m'(\mu) R_2(\mu)}{(\mu - i v/2)^2 - \rho} \frac{d\mu}{2\pi i}$.
    - **Formalization**: Summing the branch-point vanishing conditions $dw_{\mathrm{sing}}(\lambda_1) = dw_{\mathrm{sing}}(\lambda_2) = 0$ (Eq. `(5.24)`) gives $\rho(t - 1) = -i \sigma \int_S \frac{(\mu - i v/2) m'(\mu) R_2(\mu)}{(\mu - i v/2)^2 - \rho} \frac{d\mu}{2\pi i}$.
    - **Witness**: `Papers.«arxiv-2307.09030».printed_eq5_25_sign_counterexample` (`SteepestDescentWhitham.lean`).

14. **Eq. `(5.30)` (`WhithamArxiv2.tex:490–491`, `arXiv:2307.09030v1`) — Missing contour factor `σ` in differentiated `t = 1` hodograph equation**:
    - **Printed**: $1 = i \partial_x v \int_S \frac{m(\mu)}{(\mu - i v/2)^3} \frac{d\mu}{2\pi i}$.
    - **Formalization**: Differentiating Eq. `(5.28)` ($x = \sigma \int_S \frac{m(\mu)}{(\mu - i v/2)^2} \frac{d\mu}{2\pi i}$) with respect to $x$ retains $\sigma$, yielding $1 = \sigma i (\partial_x v) \int_S \frac{m(\mu)}{(\mu - i v/2)^3} \frac{d\mu}{2\pi i}$ (`t1_hodograph_deriv_nonzero_forces_rho_zero`).
    - **Witness**: `Papers.«arxiv-2307.09030».printed_eq5_30_missing_sigma_counterexample` (`SteepestDescentWhitham.lean`).

15. **Eq. `(5.31)` (`WhithamArxiv2.tex:496–497`, `arXiv:2307.09030v1`) — Zero-density hodograph LHS**:
    - **Printed**: $x + \frac{i v}{2}(t - 1) = \sigma \int_S \frac{m(\mu)}{(\mu - i v/2)^2} \frac{d\mu}{2\pi i}$.
    - **Formalization**: Taking $\rho \to 0$ in Eq. `(5.26)` and integrating by parts gives $x - v(t - 1) = \sigma \int_S \frac{m(\mu)}{(\mu - i v/2)^2} \frac{d\mu}{2\pi i}$ (`hodograph_rho_zero_limit` and `hodograph_rho_zero_limit_witness`).
    - **Witness**: `Papers.«arxiv-2307.09030».printed_eq5_29_typo_counterexample` (`SteepestDescentWhitham.lean`).

16. **Eqs. `(5.33)`–`(5.34)` (`WhithamArxiv2.tex:509–514`, `arXiv:2307.09030v1`) — Compatibility factor `i` and denominator `8` in `dΩ_t`**:
    - **Printed**: $i \partial_t d\Omega_x = 2 i \partial_x d\Omega_t$ (Eq. `(5.33)`) and $d\Omega_t = \frac{k(k - \frac{\lambda_1 + \lambda_2}{2}) - \frac{(\lambda_2 - \lambda_1)^2}{2}}{R_2(k)} dk$ (Eq. `(5.34)`).
    - **Formalization**: From $\partial_x g' \, dk = i \, d\Omega_x$ and $\partial_t g' \, dk = -2 \, d\Omega_t$ (Eq. `(5.32)`), equality of mixed partials yields $\partial_t d\Omega_x = 2 i \partial_x d\Omega_t$ (matching the paper's Eq. `(5.35)` at `WhithamArxiv2.tex:520` and Riemann-invariant Eqs. `(2.7)`–`(2.8)` at `WhithamArxiv2.tex:141–142`), and $d\Omega_t \sim \pm(k + O(1/k^2)) dk$ forces denominator $8$ in $\frac{(\lambda_2 - \lambda_1)^2}{8}$ (consistent with Eq. `(5.35)`).
    - **Witness**: `Papers.«arxiv-2307.09030».printed_eq5_32_33_counterexample` (`SteepestDescentWhitham.lean`).

### Section 5.2: Finite-Gap Solution and Genus-0 Degeneration

17. **Eq. `(5.44)` (`WhithamArxiv2.tex:581–583`, `arXiv:2307.09030v1`) — Omitted Szegő/spinor fourth-root factor and row-1 `-V` `b`-cycle monodromy mismatch in `M_±`**:
    - **Printed**: Eq. `(5.44)` omits the Szegő/spinor fourth-root factor $\gamma(k) = \prod_{j=1}^{g+1} \left(\frac{k - \lambda_{2j}}{k - \lambda_{2j-1}}\right)^{1/4}$, producing a sheet-swap matrix $\begin{pmatrix} 0 & e^{-i h_0} \\ e^{i h_0} & 0 \end{pmatrix}$ of determinant $-1$ rather than Eq. `(5.15)`'s `sdCutJump h₀` of determinant $+1$, and places $-V$ in both numerator and denominator of row 1 (with prefactor $\theta(D - V)$), so a $b$-cycle shift $\mathbf{A}^+ \mapsto \mathbf{A}^+ + B \mathbf{m}$ multiplies the row-1 theta ratio by $e^{-\mathbf{m}\cdot\mathbf{A}_g}$, leaving an uncancelled $e^{-\mathbf{m}\cdot\mathbf{V}}$ from $e^{g(k) - \int^k d\Omega_N}$ since Eq. `(5.42)` gives $\delta g = \mathbf{m}\cdot\mathbf{A}_g$ and $\delta\int d\Omega_N = \mathbf{m}\cdot\mathbf{V}$.
    - **Formalization**: `finiteGapM` (`RiemannThetaFiniteGap.lean`) incorporates the spinor matrix $(\alpha(\gamma), -\beta(\gamma); \beta(\gamma), \alpha(\gamma))$ (`spinorAlpha`, `spinorBeta`, `spinorGamma`, `spinor_fourthRoot_cut_jump`) and removes $-V$ from the row-1 theta denominators (`θ D * θ(A_g + A(k^±) - V + D) / (θ(A(k^±) + D) * θ(A_g - V + D))`), proving `a`-cycle invariance (`finiteGapM_aCycle_invariant`), full $2\times 2$ matrix $b$-cycle invariance (`finiteGapM_bCycle_invariant`), and the exact determinant-$+1$ cut jump `sdCutJump h₀` (`finiteGapM_sheet_swap_jump`), while preserving the literal formula as `finiteGapMPrinted`.
    - **Witness**: `Papers.«arxiv-2307.09030».printed_eq5_44_finiteGapM_counterexample` (`RiemannThetaFiniteGap.lean`).

18. **Eqs. `(5.45)` & `(5.49)` (`WhithamArxiv2.tex:591–593, 604–606`, `arXiv:2307.09030v1`) — Asymptotic carrier phase in `M_±` and omitted factor `i` in `(\Psi_1)_{12}, (\Psi_1)_{21}`**:
    - **Printed**: Eq. `(5.45)` writes the right asymptotic factor with scalar phase $e^{i x k - t k^2}$ on the anti-diagonal, giving $\partial_x E \, E^{-1} = i k \mathds{1} \neq U(k)$, and Eq. `(5.49)` omits the factor $i$ from $\frac{i}{2}[\sigma_z, \Psi_1] = U(0)$.
    - **Formalization**: `lax_asymptotic_psi1_matching` extracts $\frac{i}{2}[\sigma_z, \Psi_1] = U(q, p; 0)$ directly from the spatial Lax ODE on `toParametrixM k (W y k * diagExpSigmaZ (-i k y / 2))`, giving $(\Psi_1)_{12} = i p / 8$ and $(\Psi_1)_{21} = i q$ (`lax_asymptotic_psi1_matching_witness`).
    - **Witness**: `Papers.«arxiv-2307.09030».printed_eq5_45_49_asymptotic_counterexample` (`RiemannThetaFiniteGap.lean`).

19. **Eqs. `(5.46)`, `(5.49)`, & `(5.51)` (`WhithamArxiv2.tex:593–595, 604–606, 610–611`, `arXiv:2307.09030v1`) — `(\Psi_1)_{12}` prefactor and time-exponent sign in `p`**:
    - **Printed**: $(\Psi_1)_{12}$ in Eq. `(5.46)` carries numerator prefactor $\rho_0$ while Eq. `(5.49)` reads $(\Psi_1)_{12} = -p/8$, and Eq. `(5.51)` has $\exp(-\int i k_0 dx - \omega_0 dt)$ (same $-\omega_0 dt$ sign as $q$ in Eq. `(5.50)`).
    - **Formalization**: Matching $(\Psi_1)_{12} = -p/8$ with Eq. `(5.51)` requires prefactor $\rho_0 / 4$ in Eq. `(5.46)` (or $i\rho_0/4$ under $(\Psi_1)_{12} = i p / 8$), and $p = -2\rho_0 (\cdots) e^{-\Phi}$ requires opposite phase exponent $-\Phi = -\int i k_0 dx + \omega_0 dt$ so that $q p = -2\rho_0$ in genus $0$ and $(q, p)$ solve the real-field NLS system.
    - **Witness**: `Papers.«arxiv-2307.09030».printed_eq5_44_48_psi1_and_sign_counterexample` (`RiemannThetaFiniteGap.lean`).

20. **Eq. `(5.47)` & line 615 (`WhithamArxiv2.tex:599–600, 615`, `arXiv:2307.09030v1`) — Normalization of `Ω_t(z)` and `ω₀`**:
    - **Printed**: $\Omega_t(z) = \pm(2 z^2 - \omega_0) + O(1/z)$ (Eq. `(5.47)`) and $\omega_0 = 2\rho - v^2/4$ (line 615).
    - **Formalization**: Integrating $d\Omega_t / dz \sim \pm z$ from Eq. `(5.34)` yields $\Omega_t(z) = \pm(z^2/2 - \omega_0/4) + O(1/z)$, i.e., $2\Omega_t(z) = \pm(z^2 + O(1))$ (`4 ((z + i v/2) R₂(z))^2 = (2 z^2 - (ρ - v^2/2))^2 + O(z)`), while the Cole–Hopf Hamilton–Jacobi phase $-S/2$ satisfies $\partial_t(-S/2) = -(\rho/2 - v^2/4)$ (so the coefficient on $\rho$ is $1/2$ rather than $2$).
    - **Witness**: `Papers.«arxiv-2307.09030».printed_eq5_45_omega0_normalization_counterexample` (`RiemannThetaFiniteGap.lean`).

### Section 6: Flat Initial Conditions

21. **Line 647 & Eq. `(6.5)` (`WhithamArxiv2.tex:647–649`, `arXiv:2307.09030v1`) — Contour normalization `σ = i σ_v` vs. printed `σ_v = -σ`**:
    - **Printed**: Line 647 identifies Eq. `(6.4)` with Eq. `(5.31)` via $\sigma_v = -\sigma$, while Eq. `(6.5)` omits the $i$ from $\frac{d\mu}{2\pi i}$ and writes $\frac{d\mu}{2\pi}$.
    - **Formalization**: Reconciling the $\frac{d\mu}{2\pi i}$ contour normalization of Section 5.1 (`t1HodographIntegral`, `dwSingCoeff`) with the $\frac{d\mu}{2\pi}$ integral in Section 6 requires $\sigma = i \sigma_v$ (so $\sigma / (2\pi i) = \sigma_v / (2\pi)$), verified for both $t = 1$ (`t1_eq6_5_connects_t1HodographIntegral`) and $t \in (0, 1)$ (`eq6_7_8_inner_dwSing_zero` in `FlatInitialIntegrals.lean`).

22. **Eq. `(6.5)` (`WhithamArxiv2.tex:649–650`, `arXiv:2307.09030v1`) — Missing absolute value `|v|` for `v < 0`**:
    - **Printed**: $\int_{-\kappa}^{\kappa} \frac{m'(\mu)}{\mu - i v/2} \frac{d\mu}{2\pi} = v - \frac{2}{\pi}\left(2\kappa + v\arctan\frac{v}{2\kappa}\right)$.
    - **Formalization**: For $m'(\mu) = -4\mu$ and all $v \in \mathbb{R}$, the Cauchy branch cut across $[-i v/2]$ gives $|v| - \frac{2}{\pi}\left(2\kappa + v\arctan\frac{v}{2\kappa}\right)$ (and `outerPosition κ 1 v = σ_v * (|v| - ...)`).
    - **Witness**: `Papers.«arxiv-2307.09030».t1_eq6_5_neg_v_erratum` (`FlatInitialIntegrals.lean`) at $\kappa = 1, v = -2$.

23. **Eqs. `(6.6)`–`(6.7)` (`WhithamArxiv2.tex:656`, `arXiv:2307.09030v1`) — Reversed numerator and missing sign factor `σ_v`**:
    - **Printed**: $\arg\frac{\sqrt{\kappa - \lambda_2} - \sqrt{\kappa - \lambda_1}}{\sqrt{\kappa - \lambda_1} + \sqrt{\kappa - \lambda_2}}$ without a velocity sign factor $\sigma_v = \mathrm{sgn}(v)$.
    - **Formalization**: With $\lambda_{1,2} = i v/2 \mp \sqrt{\rho}$, the exact FTC integral gives numerator $\sqrt{\kappa - \lambda_1} - \sqrt{\kappa - \lambda_2}$ and the sign factor $\sigma_v$ on both $\arg Q$ and $R_2(\kappa)$ (agreeing with the printed signs when $x > 0$, i.e., $\sigma_v = -1$, once the $\arg$ numerator is swapped).
    - **Witness**: `Papers.«arxiv-2307.09030».printed_eq6_7_8_sign_counterexample` (`FlatInitialIntegrals.lean`) at $\kappa = 1, t = t(\beta = 2), x = \pm 1/\pi$.

## Source & Attribution

- **Title**: *Whitham Approach to Certain Large Fluctuation Problems in Statistical Mechanics*
- **Author(s)**: Eldad Bettelheim
- **Copyright**: Copyright © 2023 Eldad Bettelheim (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2307.09030 (`arXiv:2307.09030v1`); arXiv cond-mat.stat-mech (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a Lean 4 formalization of the mathematical definitions, identities, PDE equivalences, Riemann–Hilbert / inverse-scattering derivations, steepest-descent hodograph equations, finite-gap Riemann theta constructions, and flat-initial-condition example in `WhithamArxiv2.tex` (`arXiv:2307.09030v1`). All declarations live in `namespace Papers.«arxiv-2307.09030»` and depend strictly on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.

Section 1 (`Introduction`) introduces the KPZ/NLS background equations (`NLS1`–`NLS2`, formalized in `MadelungWhitham.lean`), and Section 7 (`Conclusion`) contains qualitative discussion and outlook prose (generalizations to derivative NLS, multi-cut soliton limits, and Whitham averaging literature) rather than numbered claims. The contour-doubling (`Fig. RHdoubling`), deformed-contour (`Fig. RGdeformed`), and hyperelliptic homology-cycle (`Fig. cycles`) diagrams included in `WhithamArxiv2.tex` (with figure images unpacked from the staged arXiv archive) are formalized in `SteepestDescentWhitham.lean` and `RiemannThetaFiniteGap.lean`. Sign, factor, domain, and typographical discrepancies in the compiled source text were repaired in the formal theorems and documented in `## Formalization Notes`.

## Module Map

- [`Papers/arxiv-2307.09030.lean`](Papers/arxiv_2307_09030/): Umbrella module exporting the full formalization.
- [`MadelungWhitham.lean`](Papers/arxiv_2307_09030/MadelungWhitham.lean) (Section 2, Eqs. `1.1`–`1.3`, `2.1`–`2.8`):
  - Coupled real-field NLS predicate `IsRealNLSSolutionOn` and Cole–Hopf / Madelung fields `coleHopfQ`, `coleHopfP`.
  - Bidirectional correspondence `coleHopf_nls_to_viscousHydro` and `viscousHydro_to_coleHopf_nls` (with non-vacuity witness `viscousHydro_and_nls_coleHopf_witness`).
  - Inviscid limit `IsInviscidHydroSolutionOn`, complex Riemann invariants `riemannInvariant₁`, `riemannInvariant₂`, and equivalence `inviscidHydro_iff_whithamTwoWave` with `IsWhithamTwoWaveOn`.
- [`InverseScatteringLax.lean`](Papers/arxiv_2307_09030/InverseScatteringLax.lean) (Sections 3–4, Eqs. `3.1`–`4.8`):
  - Lax pair `laxU`, `laxV` on `Matrix (Fin 2) (Fin 2) ℂ` built on `PaperLib.Analysis.ODE.LaxPair` and `PaperLib.Analysis.PDE.ZeroCurvature`, zero-curvature equivalence `isZeroCurvatureAt_laxUV_iff_complexNLS`, `(2,1)`-entry uniqueness `laxV_entry21_uniqueness`, and ODE bridge `lax_ode_pair_implies_isZeroCurvatureAt`.
  - Scattering-matrix evolution `evolveScatteringMatrix`, unimodularity `det_evolveScatteringMatrix`, propagator group law `laxPropagator_group`, Jost limits `laxPropagator_tendsto_jostPlus`/`Minus`, and Riemann–Hilbert factorization `rhFactorization_identity` (`G_- = G_+ G`).
- [`InverseScatteringRH.lean`](Papers/arxiv_2307_09030/InverseScatteringRH.lean) (Section 4.1, Eqs. `4.9`–`4.17`):
  - Explicit `t = 1` MFT delta-potential solution `mftPMinus`, `mftScatteringT1`, `mft_rh_factorization_pos`/`neg`, ODE verification `mftPMinus_solves_laxODE`, general-`t` jump bridge `mftJumpG_eq_rhJumpG`, UHP/LHP holomorphy (`mftGPlus1Fun_differentiableOn_uhp`, `mftGMinus1Fun_differentiableOn_lhp`), and half-plane / Stolz-sector `1 + O(1/z)` asymptotics.
- [`SteepestDescentWhitham.lean`](Papers/arxiv_2307_09030/SteepestDescentWhitham.lean) (Sections 5 & 5.1, Eqs. `5.1`–`5.36`, Figs. `RHdoubling`, `RGdeformed`):
  - `t = 1` Legendre transform `saddleLegendrePhase` and Cole–Hopf saddle ODE `t1_saddle_coleHopf_ode`.
  - `g`-function conjugation `conjugateRHJump`, `conjugateRHFactor`, upper/lower triangular decompositions `sd_region1_factorization`, `sd_region2_factorization`, contour-doubling bridge `sd_rh_doubling_bridge`, cut-jump symmetry `sd_neg_x_symmetry_conjugation`, and off-diagonal decay estimates `sd_contour_offdiag_norm`.
  - Singular differential `dwSingCoeff`, branch-point equivalence `dwSing_vanish_iff_hodograph_intervalIntegral`, `t = 1` zero-density theorem `t1_hodograph_deriv_nonzero_forces_rho_zero`, and genuine `ρ → 0` DCT/IBP limit `hodograph_rho_zero_limit` (witnessed by `hodograph_rho_zero_limit_witness`).
  - Genus-`0` meromorphic differentials `dOmegaXCoeff`, `dOmegaTCoeff` and differential compatibility equivalence `dOmega_deriv_compatibility_iff_whithamTwoWave` with `IsWhithamTwoWaveOn`.
- [`RiemannThetaFiniteGap.lean`](Papers/arxiv_2307_09030/RiemannThetaFiniteGap.lean) (Section 5.2, Eqs. `5.37`–`5.51`, Fig. `cycles`):
  - Genus-`g` Riemann theta function `thetaPaper` built on `PaperLib.AlgebraicGeometry.ThetaFunction.Koizumi` (`Matrix.IsSiegelUpperHalf`, `AlgebraicGeometry.riemannTheta`), with `2π i ℤ^g` periodicity (`thetaPaper_add_twoPiI_int`), `B`-period quasi-periodicity (`thetaPaper_add_periodB`), genus-`0` reduction (`thetaPaper_zero_eq_one`), and basepoint non-vanishing (`thetaPaper_I_smul_one_zero_ne_zero`).
  - Spinor fourth-root factor `spinorAlpha`, `spinorBeta`, `spinorGamma` (`spinor_fourthRoot_cut_jump`), repaired Baker–Akhiezer parametrix `finiteGapM` (and literal `finiteGapMPrinted`) with `a`-cycle invariance (`finiteGapM_aCycle_invariant`), full `2 × 2` `b`-cycle single-valuedness (`finiteGapM_bCycle_invariant`), and determinant-`+1` cut-swap jump (`finiteGapM_sheet_swap_jump`).
  - Large-`k` Lax residue extraction `lax_asymptotic_psi1_matching` (witnessed by `lax_asymptotic_psi1_matching_witness`), oscillatory fields `finiteGapQ`, `finiteGapP`, genus-`0` Abelian asymptotics (`genusZero_dOmega_primitives_identity`, `genusZero_omegat_asymptotic`, `genusZero_omegaN_identity`), and genus-`0` Cole–Hopf/Hamilton–Jacobi recovery (`finiteGap_genusZero_recovers_coleHopf`, `genusZero_hj_phase_connection`).
- [`FlatInitialEvolution.lean`](Papers/arxiv_2307_09030/FlatInitialEvolution.lean) (Section 6, Eqs. `6.1`–`6.4`):
  - Implicit `β(t)` bijection `mkVTimeOfBeta_bijOn`, inverse `mkBeta`, and ODE `hasDerivAt_mkBeta`.
  - Inner parabolic core `mkVRho`, `mkVVInner` with mass conservation (`mkVRho_intervalIntegral_eq`), inner PDE verification `mkV_inner_solves_inviscid_and_whitham` (witnessed by `mkV_inner_nonvacuity_witness`).
  - Outer rarefaction `mkVVOuter` inverting `outerPosition`, continuous matching at both boundaries (`tendsto_mkVVOuter_{inner,outer}_{pos,neg}`), Burgers verification `mkV_outer_solves_burgers` (witnessed by `mkV_outer_nonvacuity_witness`), and far-outer verification `mkV_far_outer_solves_inviscid`.
- [`FlatInitialIntegrals.lean`](Papers/arxiv_2307_09030/FlatInitialIntegrals.lean) (Section 6, Eqs. `6.5`–`6.7`):
  - `t = 1` singular integral evaluation `t1_singular_integral_eval`, integration-by-parts bridge `t1_ibp_eq`, and Section 5.1 bridge `t1_eq6_5_connects_t1HodographIntegral`.
  - General-`t` FTC evaluations `flat_ftc_integral1_eval`, `flat_ftc_integral2_eval`, inner closed forms `inner_mkVR2_eq`, `inner_quotient_eq`, coupled hodograph verification `eq6_7_8_inner_general`, `eq6_7_8_inner_pos_x`, and Section 5.1 `dwSingCoeff` vanishing bridge `eq6_7_8_inner_dwSing_zero`.
