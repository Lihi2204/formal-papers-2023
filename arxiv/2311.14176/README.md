# Concentration and local smoothness of the averaging process (`arXiv:2311.14176v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Federico Sau, *"Concentration and local smoothness of the averaging process"*, *Electronic Journal of Probability* 29 (2024), `arXiv:2311.14176v2`.

## Source & Attribution

- **Title**: *Concentration and local smoothness of the averaging process*
- **Author(s)**: Federico Sau
- **Copyright**: Copyright © 2024 Federico Sau (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2311.14176 (`arXiv:2311.14176v2`); DOI: https://doi.org/10.1214/24-ejp1154; Electronic Journal of Probability
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This directory formalizes Sections 1–7 of `main.tex` (`arXiv:2311.14176v2`) in `namespace Papers.arxiv_2311_14176` under `Papers/arxiv_2311_14176/` (Lake library `Papers_arxiv_2311_14176`). Every declaration in `Papers.arxiv_2311_14176` and its supporting `PaperLib` modules is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Key mathematical components formalized:

1. **Graphical construction, first-moment duality, and $L^2(\pi)$ dissipation (Section 1)**:
   independent unit-rate edge Poisson clocks (`avgEnvLaw d N`) on the discrete torus graph `discreteTorusGraph d N` (`Fin d → ZMod N`), random transition matrices `etaTransition` and mass distributions `etaProcess`, Kolmogorov forward equation, annealed random-walk mean identity $\mathbb{E}[\eta_t^\xi] = \pi_t^\xi$, worst-case Dirac reduction, Aldous–Lanoue $L^2(\pi)$ Dirichlet dissipation $\frac{\mathrm{d}}{\mathrm{d}t}\mathbb{E}[\|\eta_t^\xi/\pi - 1\|_2^2] = -\mathbb{E}[\mathcal{E}(\eta_t^\xi/\pi)]$, discrete torus Poincaré decay, and almost-sure convergence $\eta_t^\xi \to \pi$ for all $N \ge 1$ (`ae_tendsto_etaProcess_atTop`).
2. **Coupled random walks, difference walk, and renewal analysis (Sections 3–4)**:
   second-moment duality with $\mathrm{CRW}(\mathbb{T}^d_N)$, intertwining with the defect-perturbed difference walk $Z_t = X_t - Y_t$ (`diffKernel`) and defect-free double-rate walk $Z_t^0$ (`diffFreeKernel`), Duhamel integration-by-parts renewal equation $u = g + u * f$, Neumann resolvent representation, 1D cosine-mode spectral decomposition, positivity and antitonicity of $f$ and $g$, uniform short-time exponential lower bound, and subcritical multi-scale upper bound on $u(t)$.
3. **Local smoothness, gradient bounds, concentration, and hydrodynamic limit (Sections 2, 5, 6)**:
   two-sided expected Dirichlet-form bounds comparing $\mathrm{Avg}(\mathbb{T}^d_N)$ to $\mathrm{RW}(\mathbb{T}^d_N)$ (Theorem 2.1), pointwise discrete gradient estimates via Chapman–Kolmogorov and independent increments (Proposition 2.2), global $L^2(\pi)$ mixing bound (Corollary 2.3), two-sided multi-scale concentration of $\eta_t(0, \cdot)$ around $\pi_t(0, \cdot)$ and supercritical early concentration for $t_N \gg N^{2d/(d+2)}$ (Lemma 5.1 and Theorem 2.4), diffusive continuum $L^p$ limit profile against the periodic heat kernel on $\mathbb{T}^d$ (Proposition 2.5), quantitative Lipschitz hydrodynamic limit to $\partial_t \rho = \frac{1}{2}\Delta \rho$ on $\mathbb{T}^d$, and qualitative $o(1)$ hydrodynamic limit for arbitrary continuous profiles $g, \Psi \in \mathcal{C}(\mathbb{T}^d)$ (Corollary 2.6).
4. **Total-variation cutoff for the dual binomial splitting particle system (Section 7)**:
   $k$-particle configuration space `BinSplitConfig d N k`, reversibility with respect to $\mu_{k, \pi} = \mathrm{Multinomial}(k, \pi)$, multinomial intertwining $\mu_{k, \xi} P_t^k = \mathbb{E}[\mu_{k, \eta_t^\xi}]$, $L^2(\pi)$ product comparison bound, and total-variation cutoff around $\frac{1}{2} t_{\mathrm{rel}}^N \log k_N$ with window $w_k = \max(1, \frac{\log k}{N^d})$ whenever $k_N \to \infty$ and $\log k_N = o(N^d \log N)$ (Proposition 7.1).

## Module Architecture

### Paper Modules (`Papers/arxiv_2311_14176/`)

| Module | Contents |
| :--- | :--- |
| `GraphicalModel.lean` | Edge-averaging updates/matrices, generator `avgGenerator`, Poisson-clock graphical construction `avgEnvLaw`, `etaTransition`, `etaProcess`, `etaKernel`, pathwise $L^2(\pi)$ monotonicity |
| `KolmogorovDuality.lean` | Matrix generator `matrixAvgGenerator`, Kolmogorov forward equation, annealed mean identity `integral_etaProcess_eq_vecMul_heatKernelMatrix` |
| `MixingAndDissipation.lean` | `avgLpMoment`, `avgLpDist`, `rwLpDist`, `avgFluctuationL2Sq`, `avgMixingTime`, worst-case reduction, Aldous–Lanoue $L^2$ dissipation, Poincaré inequality, all-$N$ almost-sure convergence `ae_tendsto_etaProcess_atTop` |
| `DifferenceDefs.lean` | Coupled random walks `crwRate`/`crwTransition`, difference walks `diffFreeKernel`/`diffKernel`, defect operator `diffDefectOp`, renewal functions $f, g, u, \tilde g, \tilde u$ |
| `CoupledWalks.lean` | Second-moment duality, Proposition 3.1 (`dirichletForm_avg_div_eq_crw_diff`), Proposition 3.2 (`dirichletForm_avg_div_eq_diffKernel_sub`), $N = 2$ counterexamples |
| `RenewalEquation.lean` | Half-line renewal equation for `renewalUnknownU`, 1D spectral tensorization, Lemmas 4.1, 4.2, and 4.3 |
| `LocalSmoothness.lean` | Random-walk Dirichlet scaling, Theorem 2.1 (`exists_local_smoothness_bounds`), diffusive smoothness, Proposition 2.2 (`exists_pointwise_grad_sq_le`), Corollary 2.3 (`exists_avgLpMoment_two_pi_single_zero_le`) |
| `Concentration.lean` | Lemma 5.1 (`avgFluctuationL2Sq_pi_single_zero_eq_integral_dirichletForm`, `avgFluctuationL2Sq_pi_single_zero_eq_integral_diffKernel_sub`), $N = 2$ counterexample, Theorem 2.4 (`exists_concentration_bounds`), supercritical concentration |
| `HydrodynamicLimit.lean` | Proposition 2.5 (`exists_limit_profile_sup_le`, `csup_limit_profile_le`), continuum heat flow `torusHalfLaplacianFlow`, Corollary 2.6 counterexamples and repaired Lipschitz hydrodynamic limits (`exists_hydrodynamic_limit_lipschitz_le`, `csup_hydrodynamic_limit_lipschitz_le`, `exists_hydrodynamic_limit_of_lipschitz`) |
| `HydrodynamicLimitContinuous.lean` | Fixed-`(g, Ψ)` continuous counterexample (`counterexample_hdl_fixed_continuous`) and qualitative $o(1)$ hydrodynamic limit for arbitrary continuous $g, \Psi \in \mathcal{C}(\mathbb{T}^d)$ (`exists_hydrodynamic_limit_continuous`, `csup_hydrodynamic_limit_continuous_le`, `tendsto_csup_hydrodynamic_limit_continuous`) |
| `BinomialSplitting.lean` | `BinSplitConfig`, `projBinSplit`, `multinomialDist`, `binSplitTransition`, reversibility, intertwining (`vecMul_multinomialDist_binSplitTransition`), `binSplitTvDist` $L^2(\pi)$ upper bound |
| `BinomialSplittingCutoff.lean` | `binSplitCutoffWindow`, `binSplitCutoffTime`, Proposition 7.1 (`tendsto_liminf_binSplitTvDist_cutoff_lb`, `tendsto_limsup_binSplitTvDist_cutoff_ub`, `binSplit_cutoff`) |

### Supporting `PaperLib` Modules

- `PaperLib/Analysis/IntegralEquation/HalfLineRenewal.lean`: causal half-line convolution algebra, Volterra bounds, and Neumann renewal series `halfLineRenewalSeries`.
- `PaperLib/Probability/RandomWalk/DiscreteTorus/Basic.lean`: discrete torus graph `discreteTorusGraph d N`, uniform measure `torusUniform`, lazy simple random walk `torusSrwRate`, and genuine Markov-generator Dirichlet form `torusDirichletForm`.
- `PaperLib/Probability/RandomWalk/DiscreteTorus/SpectralKernel.lean`: Fourier/cosine spectral decomposition of the discrete torus heat kernel, relaxation time `torusRelaxationTime`, and spectral-gap total-variation witness.
- `PaperLib/Probability/RandomWalk/DiscreteTorus/KernelMonotonicity.lean`: positive-semidefinite spectral monotonicity and temporal antitonicity of 1D double-rate torus walk differences.
- `PaperLib/Probability/RandomWalk/DiscreteTorus/HeatKernelBounds.lean`: multi-scale Nash/spectral upper and lower bounds on the discrete torus heat kernel and its Dirichlet form (`torusDirichletScale`).
- `PaperLib/Probability/RandomWalk/DiscreteTorus/LocalLimit.lean`: quantitative $O(1/N)$ local central limit theorem and Lipschitz Riemann quadrature between `Fin d → ZMod N` and `UnitAddTorus (Fin d)`.

## Source-to-Lean Correspondence

| Source Item (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2311_14176.*`) |
| :--- | :--- |
| `eq:conv-qualitative` (lines 177–179) | `tendsto_avgLpMoment_two_atTop_zero`, `ae_tendsto_etaProcess_atTop` |
| `eq:generator-RW`, `eq:mean` (lines 201–204) | `avgGenerator_eval`, `integral_etaProcess_eq_vecMul_heatKernelMatrix`, `integral_etaKernel_eq_heatKernelMatrix` |
| `eq:wasserstein`, `eq:worst-case` (lines 189–219) | `avgLpMoment`, `avgLpDist`, `avgMixingTime`, `csup_avgLpDist_eq_pi_single_zero` |
| `eq:general-lb`, `eq:general-ub`, `eq:identity-l2` (lines 234–259) | `rwLpDist_le_avgLpDist`, `avgLpDist_le_rwLpDist_add_sqrt_avgFluctuationL2Sq`, `avgLpMoment_two_eq_add_avgFluctuationL2Sq` |
| `eq:concentration-summary` (line 251) | `tendsto_avgFluctuationL2Sq_zero_of_supercritical` |
| `eq:infinitesimal-AL`, `eq:dir-form-trivial-lb` (lines 287–293) | `avgGenerator_l2Sq`, `hasDerivWithinAt_avgLpMoment_two`, `torusDirichletForm_heatKernel_le_integral_etaProcess` |
| **Theorem 2.1** (`th:local-conv`, `eq:local-conv`, lines 322–328) | `exists_local_smoothness_lower_bound`, `exists_local_smoothness_bounds`, `exists_integral_dirichletForm_etaKernel_bounds`, `exists_local_smoothness_diffusive_bounds` |
| `eq:estimate-dir-RW` (lines 330–333) | `exists_rw_dirichletForm_bounds` |
| **Proposition 2.2** (`pr:grad-estimates`, lines 347–353) | `exists_pointwise_grad_sq_le`, `exists_pointwise_grad_sq_le_of_dist` |
| **Corollary 2.3** (`cor:l2-bound`, lines 358–364) | `exists_avgLpMoment_two_pi_single_zero_le`, `exists_avgLpMoment_two_le` |
| **Theorem 2.4** (`th:concentration`, `eq:concentration`, lines 374–381) | `exists_concentration_bounds` |
| **Proposition 2.5** (`pr:limit-profile`, lines 385–392) | `exists_limit_profile_sup_le`, `csup_limit_profile_le` |
| **Corollary 2.6** (`cor:HDL`, lines 396–404) | `torusHalfLaplacianFlow`, `hasDerivAt_torusHalfLaplacianFlow`, `exists_hydrodynamic_limit_lipschitz_le`, `csup_hydrodynamic_limit_lipschitz_le`, `exists_hydrodynamic_limit_of_lipschitz`, `exists_hydrodynamic_limit_continuous`, `csup_hydrodynamic_limit_continuous_le`, `tendsto_csup_hydrodynamic_limit_continuous` (with `counterexample_hdl_div_pi`, `counterexample_hdl_oscillatory_continuous`, `counterexample_hdl_fixed_continuous`; see `## Formalization Notes`) |
| **Proposition 3.1** (`pr:dir-form-CRW`, lines 427–432) | `dirichletForm_avg_div_eq_crw_diff` (with `counterexample_dir_form_crw_two` at $N = 2$; see `## Formalization Notes`) |
| **Proposition 3.2** (display `eq:dir-form-S`, lines 481–486) | `dirichletForm_avg_div_eq_diffKernel_sub`, `dirichletForm_rw_div_eq_diffFreeKernel_sub`, `diffFreeKernel_sub_le_diffKernel_sub` (with `counterexample_dir_form_diffKernel_two` at $N = 2$; see `## Formalization Notes`) |
| **Lemma 4.1** (`lemma:f-g-positive`, lines 577–585) | `exp_le_renewalSourceG`, `exp_le_renewalKernelF`, `antitoneOn_renewalSourceG`, `antitoneOn_renewalKernelF`, `renewalKernelF_le_mul_renewalSourceG` |
| **Lemma 4.2** (`lemma:local-conv-lb`, lines 644–649) | `exists_exp_min_mul_le_renewalUnknownU` |
| **Lemma 4.3** (`lemma:final-local-conv`, lines 688–694) | `renewalUnknownU_le_renewalMajorantU`, `exists_renewalMajorantU_le` |
| **Lemma 5.1** (`lemma:concentration1`, `eq:Nt`, `eq:Nt3`, lines 801–808) | `avgFluctuationL2Sq_pi_single_zero_eq_sub`, `avgFluctuationL2Sq_pi_single_zero_eq_integral_dirichletForm`, `avgFluctuationL2Sq_pi_single_zero_eq_integral_diffKernel_sub` (with `counterexample_concentration1_two` at $N = 2$; see `## Formalization Notes`) |
| `eq:intertwining-rel` & TV $L^2(\pi)$ bound (lines 945, 962) | `vecMul_multinomialDist_binSplitTransition`, `binSplitTvDist_le_sqrt_exp_mul_avgLpMoment` |
| **Proposition 7.1** (`pr:cutoff-bin`, lines 932–939) | `tendsto_liminf_binSplitTvDist_cutoff_lb`, `tendsto_limsup_binSplitTvDist_cutoff_ub`, `binSplit_cutoff` |

## Formalization Notes

Two minor boundary and display-level clarifications were needed to formalize `main.tex` (`arXiv:2311.14176v2`) without weakening any asymptotic theorem of the paper; each is accompanied by a public standard-Lean-axioms counterexample and sharp repaired formulation in `namespace Papers.arxiv_2311_14176`.

### 1. Torus Side-Length Boundary $N \ge 3$ in Propositions 3.1, 3.2, and Lemma 5.1

- **Source locations (`arXiv:2311.14176v2`)**:
  - **Proposition 3.1** (`pr:dir-form-CRW`, `eq:dir-form-CRW`, `main.tex:427-432`) states for all $d \ge 1$, $N \in \mathbb{N}$, $t \ge 0$, and $|e| = 1$ that $\frac{1}{d N^d}\,\mathbb{E}[\mathcal{E}(\eta_t(0, \cdot)/\pi)] = \mathbf{P}_{0,0}^{\mathrm{CRW}}(X_t - Y_t = 0) - \mathbf{P}_{0,0}^{\mathrm{CRW}}(X_t - Y_t = e)$.
  - **Proposition 3.2** (unlabeled proposition; displayed equation `eq:dir-form-S`, `main.tex:481-486`) states without restricting $N \ge 3$ that $\frac{1}{d N^d}\,\mathbb{E}[\mathcal{E}(\eta_t(0, \cdot)/\pi)] = S_t(0, 0) - S_t(e, 0)$.
  - **Lemma 5.1** (`lemma:concentration1`, `eq:Nt`, `eq:Nt3`, `main.tex:801-808`) states for all $d \ge 1$, $N \in \mathbb{N}$, $t \ge 0$, and $|e| = 1$ that $\mathbb{E}[\|\eta_t(0,\cdot)/\pi - \pi_t(0,\cdot)/\pi\|_2^2] = \frac{1}{d N^d}\int_0^t \mathbb{E}[\mathcal{E}(\eta_{t-s}(0,\cdot)/\pi)]\,\mathcal{E}(\pi_s(0,\cdot)/\pi)\,\mathrm{d}s = d N^d \int_0^t (S_{t-s}(0,0)-S_{t-s}(e,0))(S_s^0(0,0)-S_s^0(e,0))\,\mathrm{d}s$.
- **Mathematical reason**: When $N = 2$, $+1 \equiv -1 \pmod{2}$ in `ZMod 2`, so the two unit steps $\pm e_i$ coincide along each axis and `discreteTorusGraph d 2` is $d$-regular rather than $2d$-regular. Summing over nearest neighbors $|y| = 1$ contributes $d$ instead of $2d$, shifting the prefactors in Propositions 3.1, 3.2, and Lemma 5.1 by factors of $2$ at $N = 2$. At $d = 1, N = 2, t = 1$, the fluctuation variance equals $e^{-1} - e^{-2}$, whereas `eq:Nt` gives $\frac{1}{2}(e^{-1} - e^{-2})$ and `eq:Nt3` gives $2(e^{-1} - e^{-2})$.
- **Counterexamples at $d = 1, N = 2$**:
  - `Papers.arxiv_2311_14176.counterexample_dir_form_crw_two` (`CoupledWalks.lean`)
  - `Papers.arxiv_2311_14176.counterexample_dir_form_diffKernel_two` (`CoupledWalks.lean`)
  - `Papers.arxiv_2311_14176.counterexample_concentration1_two` (`Concentration.lean`)
- **Sharp repairs ($3 \le N$ and all-$N$ forms)**:
  - `Papers.arxiv_2311_14176.mul_crw_diff_eq_integral_dirichletForm` (all `N` with `[NeZero N]`) and `Papers.arxiv_2311_14176.dirichletForm_avg_div_eq_crw_diff` (`3 ≤ N`)
  - `Papers.arxiv_2311_14176.dirichletForm_avg_div_eq_diffKernel_sub` and `Papers.arxiv_2311_14176.dirichletForm_rw_div_eq_diffFreeKernel_sub` (`3 ≤ N`)
  - `Papers.arxiv_2311_14176.avgFluctuationL2Sq_pi_single_zero_eq_sub` (all `N` with `[NeZero N]`), `Papers.arxiv_2311_14176.avgFluctuationL2Sq_pi_single_zero_eq_integral_dirichletForm`, and `Papers.arxiv_2311_14176.avgFluctuationL2Sq_pi_single_zero_eq_integral_diffKernel_sub` (`3 ≤ N`)

### 2. Domain, Initial-Density Normalization, and Quadrature Regularity in Corollary 2.6

- **Source location (`arXiv:2311.14176v2`)**: **Corollary 2.6** (`cor:HDL`, `main.tex:396-404`) states for $d \ge 1$, $g \in \mathcal{C}(\mathbb{T}^d)$, $[a, b] \subset (0, \infty)$, $\xi \in \mathcal{P}(\mathbb{T}^d_N)$, and $\Psi \in \mathcal{C}(\mathbb{T}^d_N)$ that
  $$\sup_{t \in [a, b]} \mathbb{E}\!\left[\left|\sum_{x \in \mathbb{T}^d_N} \eta_{t N^2}^\xi(x)\,\Psi(x/N) - \int_{\mathbb{T}^d} h_t^g(u)\,\Psi(u)\,\mathrm{d}u\right|\right] \le \|\Psi\|_\infty \left(\frac{C}{N} + \left\|\frac{\xi}{\pi} - \frac{g(\cdot/N)}{\pi}\right\|_1\right)$$
  for $C = C(a, b, d) > 0$ and all sufficiently large $N$.
- **Mathematical clarifications**:
  1. **Test-function domain (`main.tex:400`)**: $\Psi \in \mathcal{C}(\mathbb{T}^d_N)$ is a typographical slip for $\Psi \in \mathcal{C}(\mathbb{T}^d)$, since $\Psi(u)$ is integrated over the continuum torus $\mathbb{T}^d$ on `main.tex:402` and sampled at $x/N$.
  2. **Initial-density normalization (`main.tex:402`)**: because $g : \mathbb{T}^d \to \mathbb{R}$ is already a macroscopic density relative to uniform measure (e.g., $g \equiv 1$ corresponds to $\xi = \pi$ with $h_t^1 \equiv 1$), the discrete $L^1(\pi)$ discrepancy is $\|\xi/\pi - g(\cdot/N)\|_{L^1(\pi)} = \sum_x \pi(x)\,|\xi(x)/\pi(x) - g(x/N)|$. Writing $g(\cdot/N)/\pi$ divides $g$ by $\pi \equiv N^{-d}$ a second time: for $d = 1$, $t = 1$, $\xi = \pi$, $g \equiv N^{-1}$, and $\Psi \equiv 1$, the literal initial term vanishes while the left-hand side equals $1 - N^{-1} \to 1$.
  3. **Lipschitz regularity for uniform $O(1/N)$ quadrature vs. general continuous $o(1)$ convergence**: even with the corrected initial term $\|\xi/\pi - g(\cdot/N)\|_{L^1(\pi)}$ and fixed $g \equiv 1$, no constant $C = C(a, b, d)$ independent of $\Psi$ can hold over all continuous $\Psi \in \mathcal{C}(\mathbb{T}^d)$ (`counterexample_hdl_oscillatory_continuous`), and even allowing $C$ to depend on $(g, \Psi)$, the $O(1/N)$ rate fails for the fixed continuous lacunary series $\Psi(u) = \sum_{k=0}^\infty ((k+1)(k+2))^{-1} \mathrm{Re}(e^{2\pi i \cdot 2^k u})$ at $N = 2^m$ (`counterexample_hdl_fixed_continuous`). Imposing Lipschitz continuity on $g$ and $\Psi$ restores the uniform $O(1/N)$ Riemann-sum error rate (`HydrodynamicLimit.lean`), while for arbitrary continuous $g, \Psi \in \mathcal{C}(\mathbb{T}^d)$ a qualitative $o(1)$ hydrodynamic limit holds uniformly over $t \in [a, b]$ and $\xi \in \mathcal{P}(\mathbb{T}^d_N)$ (`HydrodynamicLimitContinuous.lean`).
- **Counterexamples (`HydrodynamicLimit.lean`, `HydrodynamicLimitContinuous.lean`)**:
  - `Papers.arxiv_2311_14176.counterexample_hdl_div_pi`
  - `Papers.arxiv_2311_14176.counterexample_hdl_oscillatory_continuous` (for fixed $g \equiv 1$)
  - `Papers.arxiv_2311_14176.counterexample_hdl_fixed_continuous` (for fixed $g \equiv 1$ and fixed continuous $\Psi$)
- **Sharp repaired and qualitative continuous theorems (`HydrodynamicLimit.lean`, `HydrodynamicLimitContinuous.lean`)**:
  - `Papers.arxiv_2311_14176.exists_hydrodynamic_limit_lipschitz_le` and `Papers.arxiv_2311_14176.csup_hydrodynamic_limit_lipschitz_le` (uniform $O(1/N)$ bound with explicit dependence on $\|g\|_\infty$, $\|\Psi\|_\infty$, and Lipschitz constants $L_g, L_\Psi$)
  - `Papers.arxiv_2311_14176.exists_hydrodynamic_limit_of_lipschitz` (fixed-pair corollary giving $C'/N + \|\Psi\|_\infty \|\xi/\pi - g(\cdot/N)\|_{L^1(\pi)}$ uniformly over $t \in [a, b]$ and $\xi \in \mathcal{P}(\mathbb{T}^d_N)$)
  - `Papers.arxiv_2311_14176.exists_hydrodynamic_limit_continuous`, `Papers.arxiv_2311_14176.csup_hydrodynamic_limit_continuous_le`, and `Papers.arxiv_2311_14176.tendsto_csup_hydrodynamic_limit_continuous` (qualitative $o(1)$ hydrodynamic limit for arbitrary continuous $g, \Psi \in \mathcal{C}(\mathbb{T}^d)$)

### 3. Implicit $N \ge 3$ Convention in Lemma 4.1

- **Source location (`arXiv:2311.14176v2`)**: **Lemma 4.1** (`lemma:f-g-positive`, `main.tex:577-585`) states positivity, uniform-in-$N$ lower bounds, antitonicity, and $f \le (d + 1/2)g$ for $f$ and $g$ defined in `eq:f` (`main.tex:537`) and `eq:g-u` (`main.tex:541`).
- **Mathematical reason**: In `eq:f`, the expansion uses nearest-neighbor unit vectors $e, e' \in \mathbb{T}^d_N$ with $e' \ne \pm e$, which implicitly requires $3 \le N$ (since $+1 \equiv -1 \pmod{2}$ at $N = 2$). Moreover, at the degenerate $N = 1$ torus, $\mathbb{T}^d_1$ is a singleton so $g(t) = S_t^0(0,0) - S_t^0(e_0, 0) = 0$ (`renewalSourceG 1 1 t = 0`), violating strict positivity in part (a). The Lean formalization (`RenewalEquation.lean`) explicitly states Lemma 4.1(a)–(c) for $1 \le d$ and $3 \le N$.
