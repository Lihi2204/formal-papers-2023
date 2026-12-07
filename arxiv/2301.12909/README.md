# Dirichlet-Neumann Waveform Relaxation for Time Fractional Diffusion (`arXiv:2301.12909`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Soura Sana and Bankim C. Mandal, *"Dirichlet-Neumann Waveform Relaxation
Algorithm for Time Fractional Diffusion Equation in Heterogeneous Media"* (`arXiv:2301.12909v1`,
`math.NA`), proved unconditionally from standard Lean axioms with zero megatheorems.

## Mathematical Overview

The paper analyzes the multi-subdomain Dirichlet-Neumann Waveform Relaxation (DNWR) algorithm for
Caputo time-fractional diffusion and diffusion-wave equations
$\partial_t^{2\nu} u = \nabla \cdot (\kappa \nabla u) + f$ ($0 < \nu < 1$) on heterogeneous 1D
intervals partitioned into $N$ subdomains (both odd $2m+1$ and even $2m$ decompositions) and on 2D
rectangular strips $(0, L) \times (0, \pi)$:

1. **PDE formulation and Laplace--Fourier reduction** (`Basic`, `SubdomainSystem`, `TransferMatrix`,
   `PDEBridge`): formalizes the Caputo time derivative `caputoTimeDeriv`, 1D/2D fractional PDE
   predicates `IsCaputoDiffusionSolution1D` and `IsCaputoDiffusionSolution2D`, the time-domain DNWR
   step `IsDNWRIterate1D`, exact subdomain BVP uniqueness, tridiagonal interface flux elimination
   (`Proof_DNWR.tex`, `Appendix.tex`), and the explicit optimal relaxation matrix `SplitParams.ρHatOpt`.
2. **Sub-diffusion and stretched-exponential Laplace kernels** (`PaperLib` foundations +
   `SubdiffusionKernels`, `CausalLaplaceKernels`, `KernelEstimates1D`): formalizes signed causal
   Borel measures `CausalKernelMeasure`, sectorial Hankel contour representations, complete
   monotonicity and subordination of hyperbolic ratio kernels (Lemmas 3.3 and 4.1),
   Mainardi--Wright subordination and steepest-descent $L^1(0, t)$ tail bounds (Lemmas 3.2, 4.3,
   and 4.4), and the time-domain 1D DNWR operator `SplitParams.dnwrIter1D`.
3. **Superlinear convergence in 1D and 2D** (`Convergence1DSub`, `Convergence1DWave`,
   `HeatSubordination2D`, `LaplaceSine2D`, `Convergence2D`): proves superlinear convergence of
   order $\exp(-A k^{1/(1-\nu)})$ for 1D sub-diffusion (Theorem 4.2, $0 < \nu \le 1/2$), 1D
   diffusion-wave (Theorem 4.5, $1/2 < \nu < 1$), and 2D sub-diffusion (Theorem 5.3,
   $0 < \nu \le 1/2$, via Dirichlet sine completeness, Efros subordination, and Lemma 5.2),
   together with concrete multi-subdomain witnesses.
4. **Counterexamples and statement repairs** (`Errata`, `ErrataWave1D`, `ErrataSub2D`, and
   `README.md` (`## Formalization Notes`)): proves five concrete counterexamples on shared package
   carriers justifying every statement repair in the paper.

## Module Architecture

### Reusable `PaperLib` Foundations

| Module | Contents |
|:--- |:--- |
| `PaperLib.Analysis.LaplaceTransform.CausalKernelMeasure` | Signed causal Borel measures on $[0, \infty)$, convolution algebra, total variation, and $L^\infty(0, T)$ Young bounds |
| `PaperLib.Analysis.LaplaceTransform.SectorialHankel` | Sectorial Bromwich-to-Hankel contour deformation and real-valued inverse Laplace integrals |
| `PaperLib.Analysis.LaplaceTransform.StretchedExpLaplace` | Lévy--Mainardi stretched-exponential subordination, geometric series kernels, and steepest-descent $L^1(0, t)$ bounds |
| `PaperLib.Analysis.SpecialFunctions.HyperbolicRatioKernels` | Partial-fraction residue expansions and complete monotonicity of hyperbolic ratio functions |
| `PaperLib.Analysis.SpecialFunctions.HyperbolicSubordination` | Subordination lifting of completely monotone Laplace measures along $s \mapsto s^\nu$ ($0 < \nu \le 1$) |

### Paper Modules (`Papers/arxiv_2301_12909*`)

| Module | Contents |
|:--- |:--- |
| `Papers.arxiv_2301_12909` | Root umbrella re-exporting all 15 leaf modules |
| `Papers.arxiv_2301_12909.Basic` | `caputoTimeDeriv`, `IsCaputoDiffusionSolution1D`, `IsCaputoDiffusionSolution2D`, `IsDNWRIterate1D`, `linftyNorm`, `linftyStripNorm`, Lemma 3.1, Lemma 3.2, Lemma 5.1 |
| `Papers.arxiv_2301_12909.SubdomainSystem` | `SplitParams`, `SymParams`, `EvenParams`, subdomain BVP solutions, and the Laplace-domain interface block system |
| `Papers.arxiv_2301_12909.TransferMatrix` | Closed-form inverse tridiagonal entries, `ρHat`, and optimal transfer matrix `ρHatOpt` |
| `Papers.arxiv_2301_12909.PDEBridge` | `IsCaputoTransmissionSolution1D`, 1D error reductions, Laplace BVP uniqueness, bridges `isDNWRIterate1D_laplace_mulVec_ρHat` / `isDNWRIterate1D_laplace_mulVec_ρHatOpt`, 2D sine-mode PDE equivalence, and heterogeneous witness |
| `Papers.arxiv_2301_12909.SubdiffusionKernels` | Lemma 3.3 (i)--(ii) and Lemma 4.1 (i)--(iv) causal Laplace measures |
| `Papers.arxiv_2301_12909.CausalLaplaceKernels` | Lemma 4.3 and repaired Lemma 4.4 (i)--(v) causal Laplace kernels and $L^1(0, t)$ bounds |
| `Papers.arxiv_2301_12909.KernelEstimates1D` | Shifted/unshifted 1D kernels `ρOptShiftKernel`, `ρOptKernel`, and `dnwrIter1D` |
| `Papers.arxiv_2301_12909.Convergence1DSub` | Repaired 1D sub-diffusion convergence (Theorem 4.2, `0 < ν ≤ 1/2`), odd/even specializations, and 3-subdomain witness |
| `Papers.arxiv_2301_12909.Convergence1DWave` | Matrix $D$ (`waveEntryUpper`, `waveInfNorm`), repaired 1D diffusion-wave convergence (Theorem 4.5, `1/2 < ν < 1`), and witness |
| `Papers.arxiv_2301_12909.HeatSubordination2D` | 2D Dirichlet sine heat semigroup, Efros subordination, `heatSubordOp`, Lemma 5.2, and `heatExpOp_le` |
| `Papers.arxiv_2301_12909.LaplaceSine2D` | Dirichlet sine $L^1(0, \pi)$ completeness, joint Laplace--sine uniqueness, and `IsStrip2DOp` algebra |
| `Papers.arxiv_2301_12909.Convergence2D` | 2D DNWR recurrence `dnwrIter2D`, repaired 2D sub-diffusion convergence (Theorem 5.3, `0 < ν ≤ 1/2`), and witness |
| `Papers.arxiv_2301_12909.Errata` | Shared-carrier counterexamples `erratum1_subdiffusion_min_a_counterexample` and `erratum2_subdiffusion_ci_counterexample` |
| `Papers.arxiv_2301_12909.ErrataWave1D` | Shared-carrier counterexamples `erratum3_lemma1_counterexamples` and `erratum4_wave_convergence_counterexamples` |
| `Papers.arxiv_2301_12909.ErrataSub2D` | Shared-carrier counterexample `erratum5_2d_A_Tnu_counterexample` |

## Source-to-Lean Correspondence

| Paper Reference (the source archive) | Lean Declaration(s) |
|:--- |:--- |
| `Model_Problem_and_Algorithms.tex:5-13` (Model problem, Section 2) | `caputoTimeDeriv`, `IsCaputoDiffusionSolution1D`, `IsCaputoTransmissionSolution1D`, `IsCaputoDiffusionSolution2D`, `realLaplace_caputoTimeDeriv` |
| `Model_Problem_and_Algorithms.tex:29-61` (Multi-subdomain DNWR algorithm, Section 2) | `IsDNWRIterate1D`, `isDNWRIterate1D_error_of_solution`, `isDNWRIterate1D_error_of_transmission_solution`, `isDNWRIterate1D_error_of_diffusion_solution`, `SplitParams.isDNWRIterate1D_laplace_mulVec_ρHat`, `SplitParams.isDNWRIterate1D_laplace_mulVec_ρHatOpt` |
| `Lemmas.tex:4-15` (Lemma 3.1 (i)--(iii)) | `simpleLaplaceLemma_i`, `simpleLaplaceLemma_ii`, `simpleLaplaceLemma_iii` |
| `Lemmas.tex:18-33` (Lemma 3.2 (i)--(ii)) | `invL_expLemma_i`, `invL_expLemma_ii` |
| `Proof_DNWR.tex:3-35`, `Appendix.tex:4-110` (Laplace-domain subdomain BVP and interface block system, Section 4 & Appendix) | `SplitParams.uHatLeft`, `SplitParams.uHatMid`, `SplitParams.uHatRight`, `SplitParams.laplace_subdomain_bvp_unique`, `SplitParams.dnwr20_left`, `SplitParams.dnwr20_right` |
| `Proof_DNWR.tex:37-66`, `Appendix.tex:112-127` (Interface transfer matrix and optimal relaxation matrix, Section 4 & Appendix) | `SplitParams.ρHat`, `SplitParams.wHatNext_eq_mulVec_ρHat`, `SplitParams.ρHatOpt`, `SplitParams.wHatNext_θStar_eq_mulVec_ρHatOpt`, `SplitParams.isDNWRIterate1D_laplace_mulVec_ρHatOpt` |
| `Lemmas.tex:36-53` (Lemma 3.3 (i)--(ii)) | `positivityLemma_i`, `positivityLemma_ii` |
| `Proof_DNWR.tex:89-149,192` (Lemma 4.1 (i)--(iv) & `Proof_DNWR.tex:192` repair) | `lemma_2_i`, `lemma_2_ii`, `lemma_2_iii`, `lemma_2_iv`, `coshSinhDiffMeasure`, `coshSinhDiffMeasure_spec` |
| `Proof_DNWR.tex:151-244,478-480` (Theorem 4.2: 1D Sub-Diffusion Convergence, $0 < \nu \le 1/2$, odd & even) | `SplitParams.dnwr_sub_convergence_of_min`, `SplitParams.dnwr_sub_convergence`, `sym_dnwr_sub_convergence`, `even_dnwr_sub_convergence`, `sub_convergence_three_subdomain_witness` |
| `Proof_DNWR.tex:247-254` (Lemma 4.3) | `estimate_1`, `estimate_1_signed` |
| `Proof_DNWR.tex:256-297,328-395` (Lemma 4.4 (i)--(v)) | `lemma_1_i`, `lemma_1_i_sinh`, `lemma_1_ii`, `lemma_1_iii`, `lemma_1_iv`, `lemma_1_v` |
| `Proof_DNWR.tex:398-480` (Theorem 4.5: 1D Diffusion-Wave Convergence, $1/2 < \nu < 1$, odd & even) | `SplitParams.waveEntryBound`, `SplitParams.waveEntryUpper`, `SplitParams.waveInfNorm`, `SplitParams.dnwr_wave_convergence_of_shift`, `SplitParams.dnwr_wave_convergence`, `sym_dnwr_wave_convergence`, `even_dnwr_wave_convergence`, `wave_convergence_three_subdomain_witness` |
| `Proof_DNWR2D.tex:3-6` (2D Fourier--Laplace DNWR recurrence, Section 5) | `isCaputoDiffusionSolution2D_sine_mode_iff`, `SplitParams.dnwrStep2D`, `SplitParams.ofReal_realLaplace_sineCoeff_dnwrStep2D` |
| `Proof_DNWR2D.tex:8-13` (Lemma 5.1) | `estimate_2_fixed_time`, `estimate_2_literal` |
| `Proof_DNWR2D.tex:16-56` (Lemma 5.2) | `efros_stableSubDensity`, `efros_stretchedExpGeomKernel`, `lemma_3_general`, `lemma_3`, `heatExpOp_le` |
| `Proof_DNWR2D.tex:58-86` (Theorem 5.3: 2D Sub-Diffusion Convergence, $0 < \nu \le 1/2$) | `SplitParams.dnwr_sub_convergence_2d_of_shift`, `SplitParams.dnwr_sub_convergence_2d`, `sym_dnwr_sub_convergence_2d`, `even_dnwr_sub_convergence_2d`, `sub_convergence_2d_three_subdomain_witness` |

## Formalization Notes

All mathematical discrepancies identified in `arXiv:2301.12909v1` are formally refuted on shared
package carriers (`SymParams`, `SplitParams`, `realLaplace`, `linftyNorm`, `linftyStripNorm`)
from standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and paired with amended
theorems:

- `erratum1_subdiffusion_min_a_counterexample` (`Errata.lean`) $\leftrightarrow$
  `SplitParams.dnwr_sub_convergence` (`Convergence1DSub.lean`)
- `erratum2_subdiffusion_ci_counterexample` (`Errata.lean`) $\leftrightarrow$
  `SplitParams.subRowBound` / `SplitParams.dnwr_sub_convergence` (`Convergence1DSub.lean`)
- `erratum3_lemma1_counterexamples` (`ErrataWave1D.lean`) $\leftrightarrow$
  `lemma_1_i`--`lemma_1_v` (`CausalLaplaceKernels.lean`)
- `erratum4_wave_convergence_counterexamples` (`ErrataWave1D.lean`) $\leftrightarrow$
  `SplitParams.dnwr_wave_convergence` (`Convergence1DWave.lean`)
- `erratum5_2d_A_Tnu_counterexample` (`ErrataSub2D.lean`) $\leftrightarrow$
  `SplitParams.dnwr_sub_convergence_2d` (`Convergence2D.lean`)

### 1. Substantive Statement Discrepancies, Counterexamples, and Repairs

### Note 1 — Unscaled $h = \min_j a_j$ in Theorem 4.2 (`Proof_DNWR.tex:151-164`)

- **Printed statement:** In Theorem 4.2 (`0 < ν ≤ 1 / 2`, `Proof_DNWR.tex:151-164`), the shift
  scale is written as $h = \min_{1 \le j \le 2m+1} a_j$ instead of the diffusivity-scaled length
  $h = \min_{1 \le j \le 2m+1} h_j$ where $h_j = a_j / \sqrt{\kappa_j}$.
- **Compiled counterexample:** `Papers.arxiv_2301_12909.erratum1_subdiffusion_min_a_counterexample`
  (`Papers/arxiv_2301_12909/Errata.lean`) constructs a 3-subdomain `SymParams 1` instance with
  $a_j = 10$, $\kappa_j = 100$ ($h_j = 1$, $a_{\min} = 10$), $\nu = 1/2$, $T = 1$, and $k = 1$:
  1. Proves $\cosh(a_{\min} s^\nu)\,\hat{\rho}_{2,1}(s^\nu) \to +\infty$ as $s \to +\infty$
     (so no $L^1$ causal kernel exists for the $\cosh(a_{\min} s^\nu)$-shifted operator).
  2. Refutes the printed bound
     $\max_i \|w_i^{(1)}\|_{L^\infty(0,T)} \le (2c)^1 \exp(-\Lambda (a_{\min}/T^\nu)^{1/(1-\nu)}) \max_j \|w_j^{(0)}\|_{L^\infty(0,T)}$
     for the Laplace recurrence $\hat{w}^{(1)}(s) = \hat{\rho}_{\mathrm{opt}}(s^\nu)\,\hat{w}^{(0)}(s)$
     (under both $c_{\mathrm{lit}}(h_{\min})$ and $c_{\mathrm{lit}}(a_{\min})$).
- **Amended theorems:** `SplitParams.dnwr_sub_convergence_of_min`,
  `SplitParams.dnwr_sub_convergence`, `sym_dnwr_sub_convergence`, and `even_dnwr_sub_convergence`
  (`Papers/arxiv_2301_12909/Convergence1DSub.lean`) prove the superlinear estimate for
  $h = \min_j h_j$ (and any $0 < h \le \min_j h_j$).

### Note 2 — Row-Sum Constant $c_i$ when $h_m > h_{m+1}$ in Theorem 4.2 (`Proof_DNWR.tex:192,205-208,217-218`)

- **Printed statement:** In `Proof_DNWR.tex:192,205-208,217-218`, the diagonal term at $i = m$
  replaces $\cosh(h s^\nu)\sinh((h_{m+1} - h_m) s^\nu)/(\cosh(h_m s^\nu)\sinh(h_{m+1} s^\nu))$ by
  $\cosh(h s^\nu)/\cosh(h_m s^\nu)$ (bounding $\|\mathcal{L}^{-1}\{\gamma\hat{\rho}_{m,m}\}\|_{L^1(0,T)} \le \theta_m^* \sqrt{\kappa_{m+1}/\kappa_m}$ as if its inverse Laplace kernel were nonnegative), yielding
  $c_1 = \theta_1^* (\sqrt{\kappa_2/\kappa_1} + \sqrt{\kappa_2/\kappa_1}\,\frac{2h}{h_2})$ for
  $m = 1$ (`Proof_DNWR.tex:205`) and
  $c_m = \theta_m^* (1 + \sqrt{\kappa_{m+1}/\kappa_m} + \sqrt{\kappa_{m+1}/\kappa_m}\,\frac{2h}{h_{m+1}})$
  for $m \ge 2$ (`Proof_DNWR.tex:206`), even when $h_m > h_{m+1}$ (where
  $\cosh(h s^\nu)\sinh((h_{m+1} - h_m) s^\nu)/(\cosh(h_m s^\nu)\sinh(h_{m+1} s^\nu)) = -\cosh(h s^\nu)\sinh((h_m - h_{m+1}) s^\nu)/(\cosh(h_m s^\nu)\sinh(h_{m+1} s^\nu))$
  changes sign and has signed integral $(h_{m+1} - h_m)/h_{m+1} = -(h_m - h_{m+1})/h_{m+1}$, so its
  $L^1(\mathbb{R}_+)$ norm strictly exceeds $1$ whenever $h_m > 2 h_{m+1}$).
- **Compiled counterexample:** `Papers.arxiv_2301_12909.erratum2_subdiffusion_ci_counterexample`
  (`Papers/arxiv_2301_12909/Errata.lean`) on `SymParams 1` with $a = (10, 1, 10)$,
  $\kappa = (1, 1, 1)$ ($h_1 = 10 > h_2 = 1$, $\theta_1 = 1/2$, printed $c_{\mathrm{lit}} = 3/2$), $\nu = 1/2$:
  1. Proves $\|\mathcal{L}^{-1}\{\cosh(h s^{1/2})\hat{\rho}_{1,1}(s^{1/2})\}\|_{L^1(0,T)} > \theta_1 \sqrt{\kappa_2/\kappa_1}$
     for sufficiently large $T$, refuting `Proof_DNWR.tex:192` (underlying `Proof_DNWR.tex:205-208`).
  2. Exhibits bounded initial interface data $w^{(0)}$ violating the printed $(2c)^k$ bound at $k = 1$.
- **Amended theorems:** `coshSinhDiffMeasure` and `coshSinhDiffMeasure_spec`
  (`Papers/arxiv_2301_12909/SubdiffusionKernels.lean`) establish the total-variation bound
  `(b - a) / b` when `a ≤ b` and `1 + a / b` when `a > b` (for all $0 \le h \le \min(a, b)$),
  and `SplitParams.subRowBound` / `SplitParams.subRowNorm`
  (`Papers/arxiv_2301_12909/Convergence1DSub.lean`) replace the printed $(1 + 2 h / h_{m+1})$ factor
  multiplying $\sqrt{\kappa_{m+1}/\kappa_m}$ at $i = m_L - 1$ (combining the $j = m_L - 1$ and
  $j = m_L$ contributions) with $1$ when $h_{mL - 1} \le h_{mL}$ and
  $(1 + 2 h_{mL - 1} / h_{mL})$ when $h_{mL - 1} > h_{mL}$ (and $2 \max(1, h_i / h_{mL})$ for
  $i < m_L - 1$).

### Note 3 — Shift Condition, $n \ge 3$, and Rate in Lemma 4.4 (`Proof_DNWR.tex:256-297`)

- **Printed statement:** Lemma 4.4 (`Proof_DNWR.tex:256-297`) states $l = \min_i l_i > 0$
  across parts (i)--(v) (giving $l_1 - l = 0$ in (i), $l_1 - 2l = -l_1 < 0$ in (ii), and
  $\sum_{k=2}^{n-1} l_k - 2l \le 0$ at $n = 3$ in (iii)--(iv)), omits $n \ge 3$ in (iii)--(iv),
  and prints $-2\Lambda$ instead of $-\Lambda$ in the exponential rate of part (ii).
- **Compiled counterexample:** `Papers.arxiv_2301_12909.erratum3_lemma1_counterexamples`
  (`Papers/arxiv_2301_12909/ErrataWave1D.lean`) refutes:
  1. Existence of any $L^1_{\mathrm{loc}}$ causal inverse Laplace kernel in (i) at $l = l_1 = l_2$
     and in (ii), (iii), (iv), (v) at $l = \min_i l_i$.
  2. The $n = 2$ specialization of (iii) and (iv).
  3. The printed $-2\Lambda$ rate in part (ii) even under $2l < l_1$ ($\alpha = 3/4$, $l = 450$,
     $l_1 = 1000$, $t = 1$), via a steepest-descent lower bound on `stableSubDensity (3 / 2) 100`.
- **Amended theorems:** `lemma_1_i`, `lemma_1_i_sinh`, `lemma_1_ii`, `lemma_1_iii`, `lemma_1_iv`,
  and `lemma_1_v` (`Papers/arxiv_2301_12909/CausalLaplaceKernels.lean`), valid for all
  $0 < \alpha < 1$ under $l < l_1, l_2$ in (i), $2l < l_1$ with rate $-\Lambda$ in (ii),
  $n \ge 3$ and $\forall k,\, 2l < l_k$ in (iii)--(iv), and $n \ge 2$ and $\forall k,\, 2l < l_k$
  in (v).

### Note 4 — Theorem 4.5: 1D Diffusion-Wave Convergence (`Proof_DNWR.tex:399,403,448,454,461`)

- **Printed statement:** Theorem 4.5 (`Proof_DNWR.tex:399-466`) prints $0 < \nu \le 1/2$ in the
  theorem body for the $1/2 < \nu < 1$ theorem, sets $h = \min_j h_j / 2$ (making $h_i - 2h = 0$
  when $h_i = \min_j h_j$), carries $-2B$ into $\bar{d}_{i,i-1}$ (`Proof_DNWR.tex:448`), and writes
  $2(m - i + 1)h$ instead of $2(m - i)h$ in the exponent numerator of $d_{i,m+1}$
  (`Proof_DNWR.tex:461`).
- **Compiled counterexample:** `Papers.arxiv_2301_12909.erratum4_wave_convergence_counterexamples`
  (`Papers/arxiv_2301_12909/ErrataWave1D.lean`) on 5-subdomain `SymParams 2` models refutes:
  1. Existence of an $L^1$ causal inverse Laplace kernel for $\exp(2 h_{\mathrm{lit}} s^\nu) \hat{\rho}_{2,1}(s^\nu)$
     at $h_{\mathrm{lit}} = \min_j h_j / 2$.
  2. The $-2B$ bound on $\bar{d}_{2,1}$ (`Proof_DNWR.tex:448`).
  3. The printed $2(m - i + 1)h$ bound on 1-based $d_{1,3}$ (0-based `waveEntryBound ... 0 2`, `Proof_DNWR.tex:461`) for any shift $0 < 2h < \min_j h_j$.
- **Amended theorems:** `SplitParams.dnwr_wave_convergence_of_shift`,
  `SplitParams.dnwr_wave_convergence` (canonical $h = (\min_j h_j)/4$), `sym_dnwr_wave_convergence`,
  and `even_dnwr_wave_convergence` (`Papers/arxiv_2301_12909/Convergence1DWave.lean`).

### Note 5 — Missing $T^\nu$ Exponent in 2D Rate Constant $A$ in Theorem 5.3 (`Proof_DNWR2D.tex:63`)

- **Printed statement:** Theorem 5.3 (`Proof_DNWR2D.tex:63`) defines
  $A = (1 - \nu)\nu^{\nu/(1-\nu)}(2h/T)^{1/(1-\nu)}$ (omitting the exponent $\nu$ on $T$, whereas
  Lemma 5.2 gives $(2h/T^\nu)^{1/(1-\nu)}$), together with $h = \min_j h_j / 2$ and the matrix $D$
  from Theorem 4.5.
- **Compiled counterexample:** `Papers.arxiv_2301_12909.erratum5_2d_A_Tnu_counterexample`
  (`Papers/arxiv_2301_12909/ErrataSub2D.lean`) constructs a homogeneous 3-subdomain `SymParams 1`
  instance at $\nu = 1/2$, $T = 10^{-4}$, and $k = 1$, proving that the printed bound with $A_{\mathrm{lit}}$
  fails on `linftyStripNorm` for both $h = 1/4$ and $h_{\mathrm{lit}} = 1/2$.
- **Amended theorems:** `SplitParams.dnwr_sub_convergence_2d_of_shift`,
  `SplitParams.dnwr_sub_convergence_2d`, `sym_dnwr_sub_convergence_2d`, and
  `even_dnwr_sub_convergence_2d` (`Papers/arxiv_2301_12909/Convergence2D.lean`).

### 2. Reconciled Internal Typographical Slips

- **Subdomain PDE index, per-interface $\theta$, and jump flux in the 1D DNWR algorithm (`Model_Problem_and_Algorithms.tex:12,36,43`):**
  Prints $u_{i-1}^{(k)}$ inside $\Omega_i$, whereas `Proof_DNWR.tex:13-24` and `Appendix.tex:10-19`
  solve for $u_i^{(k)}$ on $\Omega_i$; reconciled in `IsDNWRIterate1D` (`Basic.lean`), which also
  takes per-interface relaxation $\theta : \mathrm{Fin}\,(N - 1) \to \mathbb{R}$ and one-sided
  subdomain-within derivatives `derivWithin` across jump-discontinuous interfaces
  (`IsCaputoTransmissionSolution1D`, `isDNWRIterate1D_error_of_solution` in `PDEBridge.lean`).
- **Interface index typos in the Laplace-domain interface equations (`Proof_DNWR.tex:7,34`, `Appendix.tex:19`):**
  The Dirichlet interface update at `Proof_DNWR.tex:34` writes $\hat{u}_\iota^{(k)}(x_\iota)$ for
  $\hat{u}_{\iota+1}^{(k)}(x_\iota)$ (cf. `Model_Problem_and_Algorithms.tex:58`),
  `Proof_DNWR.tex:7` writes $\hat{w}_{m+1}^{(k)}$ for $\hat{w}_{m+1}^{(k-1)}$, and `Appendix.tex:19`
  writes $\hat{z}_{\iota+1}^{(k)}$ for $\hat{z}_\iota^{(k)}$; reconciled in `SubdomainSystem.lean`
  and verified for general per-interface $\theta$ and optimal $\theta^*$ by
  `SplitParams.isDNWRIterate1D_laplace_mulVec_ρHat` and
  `SplitParams.isDNWRIterate1D_laplace_mulVec_ρHatOpt` (`PDEBridge.lean`).
- **Heat exponent variable in Lemma 5.1 (`Proof_DNWR2D.tex:8-13`):**
  Line 9 introduces $\tau > 0$, while line 11 prints $\exp(-n^2 \eta)$ (integration dummy) instead
  of $\exp(-n^2 \tau)$ (used at `Proof_DNWR2D.tex:48-49`). Both the intended fixed-time bound
  `estimate_2_fixed_time` ($\exp(-n^2 \tau)$, for all $\tau > 0$) and the literal printed integral
  `estimate_2_literal` ($\exp(-n^2 \eta)$) hold and are proved in `Basic.lean`.

## Source & Attribution

- **Title:** *Dirichlet-Neumann Waveform Relaxation Algorithm for Time Fractional Diffusion
  Equation in Heterogeneous Media*
- **Authors:** Soura Sana and Bankim C. Mandal
- **Identifier:** `arXiv:2301.12909v1` (`math.NA`), https://arxiv.org/abs/2301.12909
- **Copyright & License:** Copyright (c) 2023 the author(s). Original paper licensed under the
  Creative Commons Attribution 4.0 International License (CC BY 4.0,
  https://creativecommons.org/licenses/by/4.0/; legal code at
  https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties:** Pursuant to CC BY 4.0 Section 5, the original work is provided
  "as-is" and "as-available" without warranties or representations of any kind.
- **Modifications / Adaptation Notice:** Pursuant to CC BY 4.0 Section 3(a)(1)(B), this Lean 4
  development is an AI-generated mathematical translation and formalization of statements and
  proofs from `arXiv:2301.12909v1`, including formal counterexamples and repaired formulations
  documented in `README.md` (`## Formalization Notes`). No endorsement by the original authors is
  implied.
