# Formalization of `arXiv:2303.11627v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Maksim V. Kukushkin, *Schatten-von Neumann classes with more subtle asymptotics than one of the power type*, `arXiv:2303.11627v1` (2023-03-21).

## Formalization Notes

The items below document mathematical discrepancies identified in the compiled LaTeX source (`main.tex`, `arXiv:2303.11627v1`, 2023-03-21, compiled lines 1–1487) during formalization under standard Lean axioms, together with machine-checked counterexamples and verified repairs.

### 1. Line 289 (Section 3.1): Missing index doubling in imaginary-part singular-value bound

- **Source statement (`main.tex` line 289)**: Claims $|\lambda_n(\mathfrak{Im}\,B)| \le \tan\theta\,\lambda_n(\mathfrak{Re}\,B)$ (without index doubling) from the sectorial inequality $|\mathrm{Im}\langle B f, f\rangle| \le \tan\theta\,\mathrm{Re}\langle B f, f\rangle$, and substitutes it at line 291 to obtain $s_{2m-1}(\mathfrak{Re}^2 B + \mathfrak{Im}^2 B) \le \sec^2\theta\,s_m^2(\mathfrak{Re}\,B)$. The minimax principle only yields a same-index Rayleigh comparison when both operators preserve ordering on matching subspaces; since $\mathfrak{Im}\,B$ and $\mathfrak{Re}\,B$ need not share invariant subspaces and $\mathfrak{Im}\,B$ need not be definite, $|\mathrm{Im}\langle B f, f\rangle|$ is not monotone on orthogonal complements in the same way.
- **Counterexample (`ExamplesAndErrata.lean`: `erratum_L289_no_index_doubling`)**: On $\mathbb{C}^2$ with $\theta = \pi/4$, the compact sectorial operator
  $$B = \begin{pmatrix} 4 & 2i \\ 2i & 1 \end{pmatrix}$$
  has $\mathfrak{Re}\,B = \mathrm{diag}(4, 1)$ (so $s_1(\mathfrak{Re}\,B) = 1$ in zero-based indexing, i.e. second singular value) and $\mathfrak{Im}\,B = \begin{pmatrix} 0 & 2 \\ 2 & 0 \end{pmatrix}$ (so $s_1(\mathfrak{Im}\,B) = 2$), giving $\tan(\pi/4)\,s_1(\mathfrak{Re}\,B) = 1 < 2 = s_1(\mathfrak{Im}\,B)$.
- **Repair (`SectorialLoewner.lean`: `singularValue_imaginaryPart_two_mul_le`, `singularValue_two_mul_le_sec_mul_realPart`, `singularValue_two_mul_le_sqrt_two_sec`)**: Factoring $B = S(I + iK)S$ via Kato's bounded selfadjoint operator $K$ with $\|K\| \le \tan\theta$ gives $s_{2m}(\mathfrak{Im}\,B) \le \tan\theta\,s_m(\mathfrak{Re}\,B)$, which still yields the section's upper bound $s_{2m}(B) \le \sqrt{2}\sec\theta\,s_m(\mathfrak{Re}\,B)$ cleanly.

### 2. Line 329, Eq. (5) (Section 3.1): Missing factor of $2$ and $H^{1/2} f$ vs $H f$

- **Source statement (`main.tex` line 329, Eq. (5))**: Writes
  $$\mathrm{Im}\,(W^2 f, f) = \mathrm{Re}\,(H^{1/2} G H^{1/2} f, H^{1/2} f)$$
  when $W = H + i H^{1/2} G H^{1/2}$ with selfadjoint $H \ge 0$ and $G$.
- **Counterexample (`ExamplesAndErrata.lean`: `erratum_L329_eq1_factor_two`)**: On $\mathbb{C}^1$ with $H = 4I$, $G = I$, $W = 4(1 + i)I$, and unit vector $f = e_0$, one has $\mathrm{Im}\langle f, W^2 f\rangle = 32$ (and $\mathrm{Im}\langle W^2 f, f\rangle = -32$), whereas $\mathrm{Re}\langle H^{1/2} G H^{1/2} f, H^{1/2} f\rangle = 8$. Both sign conventions disagree with $8$ due to the missing factor of $2$ and the replacement of $H f$ by $H^{1/2} f$.
- **Repair (`SectorialSchatten.lean`: `re_im_sq_kato`, `w_sq_sectorial_of_hs_lt_one`)**: Proves the exact identity $\mathrm{Im}\langle f, W^2 f\rangle = 2\,\mathrm{Re}\langle M f, H f\rangle$ (with $M = H^{1/2} G H^{1/2}$) on a dense domain $M \subseteq \mathfrak{H}$ and uses the corrected factor of $2$ directly in `w_sq_sectorial_of_hs_lt_one`.

### 3. Line 353 (Section 3.1): Missing square root on $\lambda_1$

- **Source statement (`main.tex` line 353)**: States the intermediate matrix inequality
  $$\cot\theta \left(\sum_{k,n=1}^\infty \frac{b_{nk}^2}{\lambda_k}\right)^{1/2} < \frac{\cot\theta}{\lambda_1} \left(\sum_{k,n=1}^\infty b_{nk}^2 \frac{\lambda_n}{\lambda_k}\right)^{1/2}$$
  for increasing positive eigenvalues $0 < \lambda_1 \le \lambda_2 \le \cdots$. Since $\lambda_n / \lambda_1 \ge 1$ inside the square root, pulling $\lambda_1^{-1}$ outside yields $\cot\theta / \sqrt{\lambda_1}$ rather than $\cot\theta / \lambda_1$.
- **Counterexample (`ExamplesAndErrata.lean`: `erratum_L353_missing_sqrt`)**: On $\mathbb{C}^1$ with $\lambda_0 = 4$ (first eigenvalue), $G = I$ ($b_{00} = 1$), and $\theta = \pi/4$, the stated right-hand side equals $1/4 < 1/2$, reversing the inequality.
- **Repair (`SectorialSchatten.lean`: `w_sq_sectorial_of_hs_lt_one`)**: Proves sectoriality of $W^2$ directly on a dense domain $M \subseteq \mathfrak{H}$ from $\|M f\| \le \|H^{1/2} G H^{-1/2}\|_2 \|H f\|$ and $|\mathrm{Im}\langle f, W^2 f\rangle| \le 2 \|M f\|\,\|H f\|$ whenever $\|H^{1/2} G H^{-1/2}\|_2 < 1$, obtaining the explicit semi-angle $\arctan(2\,\|H^{1/2} G H^{-1/2}\|_2 / (1 - \|H^{1/2} G H^{-1/2}\|_2^2)) < \pi/2$ without invoking the line-353 estimate.

### 4. Line 565 (Section 3.3): Sector coercivity constant $\sec\psi$ vs $\cos\psi$

- **Source statement (`main.tex` line 565)**: Writes
  $$\mathrm{Re}\sum_{n=1}^\infty \varphi(\lambda_n)|f_n|^2 \ge \sec\psi \sum_{n=1}^\infty |\varphi(\lambda_n)|\,|f_n|^2$$
  when $\varphi(\lambda_n) \in \mathfrak{L}_0(\psi)$ with $0 \le \psi < \pi/2$. Since $\sec\psi = (\cos\psi)^{-1} \ge 1$, this reverses the true sectorial bound $\mathrm{Re}\,z \ge \cos\psi\,|z|$.
- **Counterexample (`ExamplesAndErrata.lean`: `erratum_L565_sec_vs_cos`)**: For $\psi = \pi/4$, $\varphi(\lambda_n) = 1 + i \in \mathfrak{L}_0(\pi/4)$, and $f = e_0 \in \ell^2$, the left-hand side equals $1$ while the stated right-hand side equals $\sec(\pi/4)\sqrt{2} = 2 > 1$.
- **Repair (`WeightedOperatorCalc.lean`: `satisfiesH2_diagWeightedOp`)**: Proves `(H2)` for the weighted operator $\varphi(W)$ using the valid lower bound $\cos\psi$.

### 5. Lines 600–605 (Section 3.3): Inverted $\mathrm{Re}\,\psi / \mathrm{Im}\,\psi$ inequality

- **Source statement (`main.tex` lines 600–605)**: For $\psi(z) = z^\xi \ln z \cdot \ln\ln z$ ($0 < \xi \le 1$) and $z \in \mathfrak{L}_0(\theta)$, lines 600–605 print the ratio inverted as
  $$\frac{\mathrm{Re}\,\psi(z)}{\mathrm{Im}\,\psi(z)} < (1 + \varepsilon)\tan(\xi\theta) \quad (|z| > R(\varepsilon)).$$
  As $\arg z \to 0^+$, $\arg\psi(z) \to 0^+$ while $\mathrm{Re}\,\psi(z) \to +\infty$, so $\mathrm{Re}\,\psi(z) / \mathrm{Im}\,\psi(z) \to +\infty$ (and $\mathrm{Im}\,\psi(z)$ vanishes on the positive real axis).
- **Counterexample (`ExamplesAndErrata.lean`: `erratum_L600_inverted_ratio`)**: For $\xi = 1/2$, $\theta = \pi/4$, and $\varepsilon = 1$, every $R \in \mathbb{R}$ admits $z \in \mathfrak{L}_0(\pi/4)$ with $\|z\| > R$, $\mathrm{Im}\,\psi(z) > 0$, and $\mathrm{Re}\,\psi(z) / \mathrm{Im}\,\psi(z) > 2\tan(\pi/8)$.
- **Repair (`SubtleSymbolAsymptotics.lean`: `tendsto_arg_psiFun_sub`, `psiFun_sector_eventually`)**: Proves $\arg\psi(z) - \xi\arg z \to 0$ as $\|z\| \to \infty$ in $\mathfrak{L}_0(\theta)$ and deduces that $\psi(z)$ eventually enters $\mathfrak{L}_0(\theta')$ for every $\theta' \in (\xi\theta, \pi/2)$.

### 6. Line 658 (Section 3.4): Trivial adjoint nullspace `N(L*) = {0}` for `L := a₂Δ + a₀`

- **Source statement (`main.tex` lines 656–659)**: For $L := a_2\Delta + a_0$ with arbitrary constant complex coefficients acting in $L^2(\Omega)$ ($\Omega \subset \mathbb{E}^2$ smooth bounded domain) under Dirichlet boundary conditions, claims $\mathrm{N}(L^\ast) = 0$ and $\overline{\mathrm{R}(L)} = L^2(\Omega)$ without restricting the coefficients. Whenever $a_2 = 0$ and $a_0 = 0$, or more generally when $a_2 \ne 0$ and $a_0 / a_2$ equals a Dirichlet eigenvalue of $-\Delta$ on $\Omega$, the formal adjoint $\overline{a_2}\Delta + \overline{a_0}$ annihilates the corresponding nonzero Dirichlet eigenfunction, so $\mathrm{N}(L^\ast) \ne \{0\}$.
- **Counterexample (`Laplacian2DApplication.lean`: `erratum_L658_laplacian_nullspace`)**: On $\Omega = (0, \pi) \times (0, \pi)$ with $a_2 = 1 \ne 0$ and $a_0 = 2$ ($a_0/a_2 = 2$, matching $-\Delta e_{0,0} = 2 e_{0,0}$), the nonzero Dirichlet eigenfunction $e_{0,0}(x_0, x_1) = \frac{2}{\pi}\sin x_0 \sin x_1 \in L^2(\Omega)$ vanishes on $\partial\Omega$, solves $\overline{a_2}\Delta e_{0,0} + \overline{a_0} e_{0,0} = 0$, and satisfies $\langle e_{0,0}, L f\rangle = 0$ for all $f \in \mathfrak{M}_\Delta$.
- **Repair (`Laplacian2DApplication.lean`: `lap2Nullspace_trivial`; `GeneralLaplacian2DApplication.lean`: `genLap2Nullspace_trivial`)**: Proves $\mathrm{N}(L^\ast) = \{0\}$ unconditionally under the sectorial coefficient hypothesis $-a_2 \in \mathfrak{L}_0(\theta) \setminus \{0\}$ and $a_0 \in \mathfrak{L}_0(\theta)$ ($0 \le \theta < \pi/2$), both concretely on $(0, \pi)^2$ and on arbitrary nonempty bounded open domains $\Omega \subset \mathbb{E}^2$, guaranteeing $-a_2 \lambda_k(-\Delta_\Omega) + a_0 \ne 0$ for all $k$.

### 7. Lines 660–671 (Section 3.4): Spectral shift $-u'' + 16u$ for 1D Sturm–Liouville $\varphi(L)$ inversion

- **Source statement (`main.tex` lines 660–671, Section 3.4)**: Applies the subtle operator-function framework ($\mu = 2$, $\xi = 1/2$) to the 1D Dirichlet Sturm–Liouville operator $L u = -u''$ on $(0, \pi)$, whose Dirichlet eigenvalues are $\lambda_n = (n + 1)^2$ ($n \ge 0$, i.e., $1, 4, 9, \dots$).
- **Issue (`DifferentialApplications.lean`: `phiFun_sturmLiouvilleEig_zero`)**: Under Eq. (11), $\varphi(z) = z^{\kappa/2} (\ln z)^\kappa (\ln\ln z)^\kappa$ vanishes at the lowest eigenvalue $\lambda_0 = 1$ ($\ln 1 = 0$, giving `phiFun (1/2) κ 1 = 0`), so unshifted $\varphi(-u'')$ is not invertible (consistent with `main.tex` line 627's restriction to sufficiently large $|z|$); moreover at $\lambda_1 = 4 < e^e$ one has $0 < \ln\ln 4 < 1$ and $\psi(4) = 2\ln 4 \ln\ln 4 < 1$, so $\ln \varphi(\lambda_1) < 0$.
- **Repair (`DifferentialApplications.lean`: `sl_theorem1_memSchattenStar_half`, `sturmLiouville_subtle_theorem3`; `ExamplesAndErrata.lean`: `sturmLiouville_domain_and_asymptotics`)**: Proves `(H1)`/`(H2)`, Theorem 1 ($R_L \in \mathfrak{S}^\star_{1/2}$), $D_1(L) \subseteq D_1(\varphi)$, and `logPowDeriv` asymptotics directly for the unshifted operator $-u''$, and instantiates Theorem 3 for the positive spectral shift $-u'' + 16u$ (where all eigenvalues satisfy $\lambda_n + 16 \ge 17 > e^e$, ensuring $\ln(\ln(\lambda_n + 16)) > 1$, $\varphi(\lambda_n + 16) > 1$, and comparison with `example1Seq κ 16`).

### 8. Line 835 (Section 3.5): Inverted singular-value exponent `s_m⁻¹` vs `s_m`

- **Source statement (`main.tex` line 835, Section 3.5 counting-function relation)**: Writes
  $$s_m^{-1}(B) = o(m^{-1/\rho}) \implies \frac{n(r)}{r^\rho} \to 0$$
  for compact operators with singular values $s_m(B) \to 0$. Because $s_m(B)^{-1} \to +\infty$ while $m^{-1/\rho} \to 0$ for $\rho > 0$, the premise $s_m^{-1}(B) = o(m^{-1/\rho})$ cannot hold for any nonzero compact operator, whereas lines 837 and 841 clarify that the intended hypothesis is $s_m(B) = o(m^{-1/\rho})$.
- **Counterexample (`DifferentialApplications.lean`: `erratum_L835_singularValue_inv_typo`)**: For every $\rho > 0$, the diagonal Example 2 operator `example2Op ρ` satisfies compactness, sectoriality ($\theta = 0$), $B \in \mathfrak{S}^\star_\rho$, $s_m(B) = o((m+1)^{-1/\rho})$, and $n(r)/r^\rho \to 0$, yet $\neg\, (s_m(B)^{-1} = o((m+1)^{-1/\rho}))$.
- **Repair (`SubtleSymbolAsymptotics.lean`: `countingFun_div_rpow_tendsto_zero_of_isLittleO`; `AbelLidskii.lean`: `theorem2_abelLidskii`)**: Proves the implication $n(r)/r^\rho \to 0$ and Theorem 2 directly from the valid rate $s_m(B) = o((m+1)^{-1/\rho})$.

### 9. Lines 837 and 1111 (Section 3.5): Degenerate `m = 1` index in `(m ln m)^{-1/ρ}`

- **Source statement (`main.tex` lines 837 and 1111)**: Specifies $s_m = (m \ln m)^{-1/\rho}$ under $1$-based indexing $m \in \mathbb{N} = \{1, 2, \dots\}$. At $m = 1$, $1 \ln 1 = 0$, making $(1 \ln 1)^{-1/\rho}$ singular ($0^{-1/\rho}$ with $-1/\rho < 0$).
- **Verification (`DifferentialApplications.lean`: `erratum_L837_one_log_one`)**: Verifies $1 \ln 1 = 0$ and $-1/\rho < 0$, while shifting the index to $n + 2$ ($((n + 2)\ln(n + 2))^{-1/\rho}$, as in `example2SV`) gives strictly positive singular values for all $n \in \mathbb{N}$ while preserving `example2Op` in $\mathfrak{S}^\star_\rho$ and $s_n = o((n+1)^{-1/\rho})$.

### 10. Line 876, Theorem 3 (Section 3.5): Intra-block index for $\alpha > 1$

- **Source statement (`main.tex` line 876 vs line 1033)**: Theorem 3 (line 876) states the intra-block inequality with upper index on the right-hand side:
  $$|\lambda_{N_\nu + k}|^{-1} - |\lambda_{N_\nu + k - 1}|^{-1} \le K |\lambda_{N_\nu + k}|^{\alpha - 1}, \quad k = 2, 3, \dots, N_{\nu+1} - N_\nu,$$
  whereas the proof (line 1033, obtained by negating the Agranovich gap condition at line 896) yields the lower-index bound $|\lambda_{N_\nu + k}|^{-1} - |\lambda_{N_\nu + k - 1}|^{-1} \le K |\lambda_{N_\nu + k - 1}|^{\alpha - 1}$. When $0 < \alpha < 1$, monotonicity of $x \mapsto x^{\alpha - 1}$ gives $|\lambda_{N_\nu + k - 1}|^{\alpha - 1} \le |\lambda_{N_\nu + k}|^{\alpha - 1}$, so literal line 876 follows from line 1033. When $\alpha > 1$, $|\lambda_{N_\nu + k}|^{\alpha - 1} \le |\lambda_{N_\nu + k - 1}|^{\alpha - 1}$, so literal line 876 is strictly stronger and can fail even jointly with the inter-block gap inequality at line 872.
- **Counterexample (`ErratumL876.lean`: `erratum_L876_alpha_gt_one`)**: Constructs an explicit compact positive diagonal (hence sectorial with $\theta = 0$) operator $B$ on $\ell^2(\mathbb{N}, \mathbb{C})$ satisfying $B \in \mathfrak{S}^\star_{3/2}$ and $(\ln^{1+2/3} x)'_{s_m(B)^{-1}} = o((m + 1)^{-2/3})$, for which no eigenvalue enumeration `ev`, bracket sequence `N`, and constant $K > 0$ can satisfy both the gap condition (line 872) and the literal upper-index intra-block condition (line 876) simultaneously.
- **Repair (`AbelLidskii.lean`: `theorem3_abelLidskii_with_gaps`, `theorem3_abelLidskii_with_gaps_of_lt_one`)**: `theorem3_abelLidskii_with_gaps` proves the valid line-1033 lower-index bound jointly with line 872 and `(S1)` for all positive non-integer $\alpha > 0$, while `theorem3_abelLidskii_with_gaps_of_lt_one` additionally proves the literal line-876 upper-index bound whenever $0 < \alpha < 1$.

### 11. Line 902 (Section 3.5): Mean-value lower-bound exponent $p + 1$ vs $p - 1$

- **Source statement (`main.tex` line 902)**: For $p \ge 1$ and $\xi_{n+1} \ge \xi_n > 0$ with $\Delta\xi_n := \xi_{n+1} - \xi_n$, writes $\xi_{n+1}^p - \xi_n^p \ge p\,\xi_n^{p+1}\Delta\xi_n$. By the mean value theorem applied to $x \mapsto x^p$ (whose derivative is $p x^{p-1}$, matching the denominator $\xi_n^{p-1}$ at line 900), the lower-bound exponent is $p - 1$ rather than $p + 1$.
- **Counterexample (`ExamplesAndErrata.lean`: `erratum_L902_mvt_exponent`)**: With $p = 2$, $\xi_0 = 2$, $\xi_1 = 3$, one gets $\xi_1^p - \xi_0^p = 5 < 16 = p\,\xi_0^{p+1}(\xi_1 - \xi_0)$.
- **Repair (`BetaIntegralAndGaps.lean`: `exists_frequently_power_gap`)**: Proves the Agranovich power-gap implication using the exact derivative lower bound with exponent $p - 1$.

### 12. Line 1117 (Section 3.5, Example 2): Polar angle condition on `f ∈ R(B)` vs `f ∈ H`

- **Source statement (`main.tex` line 1117, Example 2)**: Requires
  $$\bigl|\arg(f, e_n) - \arg(f, g_n)\bigr| < \theta, \quad n \in \mathbb{N},\; f \in \mathrm{R}(B),$$
  claiming this implies $\Theta(B) \subseteq \mathfrak{L}_0(\theta)$. When $\mathrm{R}(B)$ is not dense in $\mathfrak{H}$, a condition tested only on $\mathrm{R}(B)$ cannot control $(Bf, f)$ on $\mathrm{R}(B)^\perp$ or mixed vectors $f = u + v$.
- **Counterexample (`DifferentialApplications.lean`: `erratum_L1117_polar_range_insufficient`)**: On $\ell^2(\mathbb{N}, \mathbb{C})$ with standard orthonormal basis $\{u_k\}_{k \ge 0}$, take $\rho = 3/2$, $s_n = ((n + 2)\ln(n + 2))^{-2/3} > 0$, $e_n = u_{n+1}$, and $g_n = U e_n$ where $U$ is the unitary swap of coordinates $0$ and $1$ ($g_0 = u_0$, $g_n = e_n$ for $n \ge 1$). Then $B f = \sum_{n=0}^{\infty} s_n \langle e_n, f\rangle g_n$ is compact, satisfies $B \in \mathfrak{S}^\star_{3/2}$, $s_n(B) = s_n = o((n+1)^{-2/3})$, and $B^\ast B e_n = s_n^2 e_n$; moreover every $f \in \mathrm{R}(B)$ satisfies $\langle e_0, f\rangle = 0$ and $\langle e_n, f\rangle = \langle g_n, f\rangle$ ($n \ge 1$), so the polar-series angle inequality `< \pi/4` holds whenever both inner products are nonzero for all $f \in \mathrm{R}(B)$, yet at $f_0 = u_0 - u_1 \notin \mathrm{R}(B)$ one has $\langle f_0, B f_0\rangle = -s_0 < 0$, so `¬ IsSectorialCLM B (π/4)`.
- **Repair (`ExamplesAndErrata.lean`: `isSectorialCLM_of_polar_series_arg`)**: Replaces $f \in \mathrm{R}(B)$ with $f \in \mathfrak{H}$ (which yields `IsSectorialCLM B θ` cleanly whenever $|\arg\langle e_n, f\rangle - \arg\langle g_n, f\rangle| \le \theta$ for all nonzero inner products).

## Source & Attribution

- **Title**: *Schatten-von Neumann classes with more subtle asymptotics than one of the power type*
- **Author(s)**: Maksim V. Kukushkin
- **Copyright**: Copyright © 2023 Maksim V. Kukushkin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2303.11627 (`arXiv:2303.11627v1`, 2023-03-21); arXiv math.FA (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every module under `Papers/arxiv_2303_11627/` compiles with zero `sorry`s under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) only, with zero external axioms or open conjectures assumed.

### Formalized Results from `main.tex` (Compiled Lines 1–1487)

- **Section 3.1 (Theorem 1 and Square Sectoriality)**:
  - Compact positive square roots, Loewner monotonicity of singular values, Kato's factorization `B = S(I + iK)S`, and upper singular-value estimates for sectorial operators (`singularValue_imaginaryPart_two_mul_le`, `singularValue_two_mul_le_sec_mul_realPart`, `singularValue_two_mul_le_sqrt_two_sec`), built on canonical `Complex.closedSector`, Mathlib Hermitian parts `ℜ`/`ℑ`, and `ContinuousLinearMap.realPart_sq_add_imaginaryPart_sq`.
  - Form extensions and Kato's second representation `sectorialFormInv = S(I + iG)⁻¹S` under `(H1)` and `(H2)`, yielding two-sided singular-value equivalence with `realFormInv` and `ℜ (sectorialFormInv)`.
  - Square sectoriality (`re_im_sq_kato`, `w_sq_sectorial_of_hs_lt_one`, and unbounded non-vacuity witness `exists_unbounded_w_sq_sectorial_witness`) on a dense domain $M \subseteq \mathfrak{H}$ under `‖H^{1/2} G H^{-1/2}‖_2 < 1` (Eqs. (6)–(7)).
  - **Theorem 1** (`theorem1_memSchattenStar_of_twoSided`, `theorem1_branches`): `R_W ∈ S^*_{1/μ}` under `(H1)`, `(H2)`, and `s_n(R_H) ≍ (n + 1)^{-μ}`.
- **Section 3.2 (Example 1)**:
  - `example1Seq`, `example1Seq_memSchattenStar_diag`, and `example1Seq_logPowDeriv_isLittleO` establishing `(ln^{1+κ} x)' = o((n + 1)^{-κ})` and `MemSchattenStar (1/κ)`.
- **Section 3.3 (Weighted Operator Functions, Contour-Series Equivalence, and Subtle Symbols)**:
  - Weighted Hilbert spaces and diagonal operator `diagWeightOp` / `diagWeightedOp`, verification of `(H1)` and `(H2)` (`satisfiesH2_diagWeightedOp`), and `diagRealPartOp_eigenvalue_iff` (Eq. (10)).
  - Contour residue equivalence (`contourRes_circleCycle`, `tendsto_contourRes_circleCycle`) and `ℓ²`-norm convergence of regularized Abel–Lidskii series (`tendsto_contourEvalApprox`, `tendsto_diagRegOp_apply`).
  - Holomorphic symbol asymptotics for `psiFun` and `phiFun` (`tendsto_arg_psiFun_sub`, `psiFun_sector_eventually`, `re_phiFun_asymp`, `logPowDeriv_re_phiFun_isLittleO`) and normal restriction (`subtle_normal_restriction_order`).
- **Section 3.4 (Concrete Differential Operators: 2D Dirichlet Laplacian and 1D Dirichlet Sturm–Liouville)**:
  - **2D Dirichlet operator `L := a₂Δ + a₀` (`main.tex` lines 656–659, `μ = 1`) on general domains**: `GeneralLaplacian2DApplication.lean` constructs `L = a₂Δ + a₀` on the complexified $H^1_0(\Omega)$ Dirichlet eigenbasis `MGenLap2 ⊆ L²(Ω)` for any nonempty bounded open domain $\Omega \subset \mathbb{E}^2$ (in particular any nonempty smooth bounded domain), proves Courant–Hilbert Weyl bounds `e₁ (k + 1) ≤ λ_k(-Δ_Ω) ≤ e₂ (k + 1)` (`genLap2_weyl_bounds`), distributional PDE agreement against `C_c^∞(Ω)` (`genLap2OpOnCore_distributional`), `(H1)`/`(H2)` verification (`genLap2_satisfies_H1_H2`), trivial adjoint nullspace `N(L*) = {0}` and dense range (`genLap2Nullspace_trivial`, `genLap2_dense_range`) under sectorial coefficient hypotheses, Theorem 1 `MemSchattenStar 1` and subtle `φ(L)` order (`genLap2_theorem1_and_subtle_order`), and a concrete non-rectangular unit-disk witness (`genLap2_unitBall_witness`).
  - **2D Dirichlet operator `L := a₂Δ + a₀` on `(0, π)²`**: `Laplacian2DApplication.lean` gives the explicit Fourier-sine construction on `MLap2 ⊆ L²((0, π)²)` via `TauCeti.laplacian`, explicit Weyl bounds `k + 1 ≤ λ_k(-Δ) ≤ 8(k + 1)`, `(H1)`/`(H2)`, `N(L*) = {0}`, Theorem 1 `MemSchattenStar 1` + subtle `φ(L)` order (`lap2_theorem1_and_subtle_order`), and `erratum_L658_laplacian_nullspace`.
  - **Connected 1D Dirichlet Sturm–Liouville (`main.tex` lines 660–671, `μ = 2`, `ξ = 1/2`)**: complete Hilbert basis `dirichletSinBasis` on `L²(0, π)`, boundary/ODE verification `dirichletSin_boundary_and_ode`, explicit differential operator `sturmLiouvilleRawOp` (`-u'' + a₀ u`) on `MSL`, `(H1)`/`(H2)` and Theorem 1 `MemSchattenStar (1/2)` for `-u''` (`sl_satisfies_H1_H2`, `sl_theorem1_memSchattenStar_half`), `phiFun (1/2) κ 1 = 0` at `λ₀ = 1`, and full wiring of `-u'' + 16u` through `sectorialFormInv` to `theorem3_abelLidskii_with_gaps` (`sturmLiouville_subtle_theorem3`, `sturmLiouville_subtle_theorem3_concrete`).
  - **Section 3.4 subsections 1–4 (lines 676–775)**: Kolmogorov operator, elliptic + Kipriyanov combination, elliptic + Riesz potential combination, and shift-semigroup fractional-power perturbation recall concrete PDE and fractional operator definitions from prior literature without stating or proving separate theorems in `main.tex`.
- **Section 3.5 (Theorems 2 and 3, Remark, and Example 2)**:
  - Resolvent estimates outside closed sectors (`isUnit_one_sub_smul_and_norm_ringInverse_le`), quasinilpotent sectorial rigidity (`quasinilpotent_sectorial_eq_zero`), root-subspace residue blocks (`sum_eigenvalueResidueTerm_eq_cycleIntegral`), and contour cell telescoping (`satisfiesS1_of_ring_bounds`).
  - Integral transform Eq. (14) (`tendsto_log_mul_betaIntegral_zero`), canonical product bound (`tprod_one_add_mul_singularValue_le_exp_beta`), Section 3.5 counting-function implications (`countingFun_div_rpow_tendsto_zero_of_isLittleO`, `log_mul_countingFun_div_rpow_tendsto_zero_of_logPowDeriv`), Agranovich power gaps (`exists_frequently_power_gap`), and annular Levin minimum-modulus resolvent bounds (`exists_annular_resolvent_bound`).
  - **Theorem 2** (`theorem2_abelLidskii`): Abel–Lidskii basis expansion `(S1)` under `s_n(B) = o(n^{-1/α})` for positive non-integer `α` and `θ < π / (2α)`.
  - **Theorem 3** (`theorem3_abelLidskii_with_gaps`, `theorem3_abelLidskii_with_gaps_of_lt_one`): Abel–Lidskii expansion `(S1)` with power-type inter-block gaps (line 872) and intra-block clustering (line 1033 for all positive non-integer `α > 0`, and literal line 876 for `0 < α < 1`; see `## Formalization Notes` for `α > 1`).
  - **Remark** (lines 1092–1108): unconditional Schatten-star equivalence `memSchattenStar_iff_realPart_of_isSectorialCLM`, `sectorial_isLittleO_singularValue_of_realPart`, and `sectorial_logPowDeriv_isLittleO_of_realPart`.
  - **Example 2**: polar sectoriality criteria (`isSectorialCLM_of_polar_series`, `isSectorialCLM_of_polar_series_arg`), diagonal operator `example2Op_theorem2_cond`, and strictly non-normal witness `example2NonNormalOp_properties`.
- **Joint Non-Vacuity Witnesses & Formalization Notes Counterexamples**:
  - Concrete non-selfadjoint / non-normal joint witnesses (`theorem1_joint_witness`, `theorem2_joint_witness`, `theorem3_joint_witness`) and machine-checked counterexamples for compiled-source discrepancies (detailed in `## Formalization Notes`).

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2303_11627/Defs.lean` | Sectors, sectorial CLMs, `MemSchattenStar`, `countingFun`, `logPowDeriv`, `(H1)`/`(H2)`, Hankel contour integrals, Lidskii blocks, `(S1)` |
| `Papers/arxiv_2303_11627/BetaIntegralAndGaps.lean` | Beta integral transform (Eq. (14)), canonical product bound, Agranovich power-gap lemmas |
| `Papers/arxiv_2303_11627/WeightedOperatorCalc.lean` | Example 1, weighted Hilbert space `(H1)`/`(H2)`, real-part eigenvalues (Eq. (10)) |
| `Papers/arxiv_2303_11627/SubtleSymbolAsymptotics.lean` | Symbols `psiFun`, `phiFun` (Eq. (11)) and Section 3.5 counting-function implications |
| `Papers/arxiv_2303_11627/SectorialLoewner.lean` | Compact positive square roots, Loewner monotonicity, Kato factorization, Eq. (4) upper singular-value bounds |
| `Papers/arxiv_2303_11627/KatoForms.lean` | Form extensions, `realFormInv`, `sectorialFormInv`, Kato's second representation, two-sided singular-value equivalence |
| `Papers/arxiv_2303_11627/SectorialSchatten.lean` | Square sectoriality (Eqs. (5)–(7), unbounded witness), Theorem 1 (`theorem1_branches`), asymptotic Remark |
| `Papers/arxiv_2303_11627/ExamplesAndErrata.lean` | Section 3.3 contour-series equivalence & normal restriction, 1D Dirichlet basis & asymptotics, Example 2, six formalization notes counterexamples |
| `Papers/arxiv_2303_11627/SpectralResolvent.lean` | Sectorial/Neumann resolvent bounds (Lemma 6), quasinilpotent sectorial rigidity, infinite eigenvalue enumeration |
| `Papers/arxiv_2303_11627/SpectralResidue.lean` | Root-subspace residue evaluation Eqs. (2)–(3) via pullback cycles |
| `Papers/arxiv_2303_11627/SpectralContour.lean` | Annular sector contour cells and telescoping criterion `satisfiesS1_of_ring_bounds` |
| `Papers/arxiv_2303_11627/AbelLidskiiRing.lean` | Annular minimum-modulus resolvent and Hankel arc estimates (Section 3.5) |
| `Papers/arxiv_2303_11627/AbelLidskii.lean` | Unconditional `ℜ` equivalence, Theorem 2, Theorem 3 (including `0 < α < 1` upper-index case) |
| `Papers/arxiv_2303_11627/ErratumL876.lean` | Counterexample `erratum_L876_alpha_gt_one` refuting literal line 876 jointly with line 872 at `α = 3/2` |
| `Papers/arxiv_2303_11627/JointWitnesses.lean` | Joint non-selfadjoint / non-normal non-vacuity witnesses for Theorems 1, 2, and 3 |
| `Papers/arxiv_2303_11627/GeneralLaplacian2DApplication.lean` | General-domain 2D Dirichlet operator `L := a₂Δ + a₀` (`μ = 1`) on arbitrary nonempty bounded open `Ω ⊂ E²`, Courant–Hilbert Weyl bounds, distributional PDE, `N(L*) = {0}`, dense range, Theorem 1 + subtle order, unit-disk witness |
| `Papers/arxiv_2303_11627/Laplacian2DApplication.lean` | Concrete `(0, π)²` 2D Dirichlet operator `L := a₂Δ + a₀` (`μ = 1`), explicit Weyl bounds, `N(L*) = {0}`, Theorem 1 + subtle order, `erratum_L658_laplacian_nullspace` |
| `Papers/arxiv_2303_11627/DifferentialApplications.lean` | Connected 1D Sturm–Liouville (`-u''` and `-u'' + 16u` wired to Theorem 3) and formalization notes counterexamples (`L1117`, `L835`, `L837/1111`) |

### Supporting Paper-Independent `PaperLib` Modules Added

- `PaperLib/Analysis/Complex/HadamardFactorization/LevinMinimumModulus.lean`: Levin's minimum modulus theorem on annuli for holomorphic and entire functions (`Complex.exists_radius_norm_ge_exp_neg_of_entire`), proved under standard Lean axioms.
- `PaperLib/Analysis/FredholmDeterminant/SingularValueBounds.lean`: Lidskii determinant and resolvent product bounds (building on `PaperLib.Analysis.FredholmDeterminant.Carleman`), Ky Fan power bounds on singular values and counting functions, Weyl's multiplicative inequality (`ContinuousLinearMap.prod_norm_diag_le_prod_singularValue`), and Gohberg–Krein's eigenvalue-decay corollary, proved under standard Lean axioms.
