# PENDANTSS: PEnalized Norm-ratios Disentangling Additive Noise, Trend and Sparse Spikes (`arXiv:2301.01514v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory, optimization model, Smoothed $p$-Over-$q$ (SPOQ)
and Smoothed One-Over-Two (SOOT) norm-ratio penalties, Trust-Region Block-Coordinate Variable
Metric Forward-Backward (TR-BC-VMFB) algorithm, sufficient-decrease lemmas, global
Kurdyka–Łojasiewicz (KL) convergence theorem, box/unit-simplex projection specialization, and
SNR/TSNR evaluation metrics from:

- **Authors**: Paul Zheng, Emilie Chouzenoux, Laurent Duval
- **Title**: *PENDANTSS: PEnalized Norm-ratios Disentangling Additive Noise, Trend and Sparse Spikes*
- **arXiv Version**: `arXiv:2301.01514v2` (https://arxiv.org/abs/2301.01514; *IEEE Signal Processing Letters*, vol. 30, pp. 215–219, 2023, DOI: https://doi.org/10.1109/LSP.2023.3251891)

## Scope

All mathematical definitions, lemmas, propositions, and theorems in `main.tex` (Sections I–IV) and
`supplementary_final.tex` (Section 1) are formalized under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`s, zero external `megatheorem` axioms, and zero
open-conjecture assumptions:

- **Formalized mathematical content**:
  - The discrete additive-convolutive observation model $\bm{y} = \overline{\bm{s}} \ast \overline{\bm{\pi}} + \overline{\bm{t}} + \bm{n}$ with zero-padded 1D discrete convolution (Eq. (1), Section IV-A);
  - The BEADS low-pass trend estimator $\widehat{\bm{t}} = \bm{L}(\bm{y} - \widehat{\bm{\pi}} \ast \widehat{\bm{s}})$, high-pass operator $\bm{H} = \mathbf{Id}_N - \bm{L}$, and quadratic data-fidelity functional $\rho(\bm{s}, \bm{\pi}) = \frac{1}{2}\|\bm{H}(\bm{y} - \bm{\pi} \ast \bm{s})\|^2$ with its exact partial gradients and Lipschitz constants (Eqs. (3)–(4), Section III-A);
  - The smoothed $\ell_{p,\alpha}$ and $\ell_{q,\eta}$ quasi-norm/norm approximations and the SPOQ penalty $\Psi(\bm{s}) = \log((\ell_{p,\alpha}^p(\bm{s}) + \beta^p)^{1/p} / \ell_{q,\eta}(\bm{s}))$ for $p \in (0, 2)$ and $q \in [2, \infty)$, together with $C^1$ smoothness, global Lipschitz continuity of $\nabla \Psi$, and strict local minimality at $\bm{0}_N$ under Condition (9) (Eqs. (6)–(9), Section II-B);
  - The trust-region $\ell_q$-ball complement $\overline{\mathcal{B}}_{q,\rho}$, diagonal MM metric $\bm{A}_{1,\rho}(\bm{s}_k, \bm{\pi}_k)$, quadratic majorization inequality (Eqs. (13)–(15)), trust-region radius schedule $\rho_{k,i}$ (Eq. (16)), and finite termination of the inner trust-region loop (Section III-B.1);
  - The composite objective $\Omega(\bm{s}, \bm{\pi}) = f(\bm{s}, \bm{\pi}) + g(\bm{s}, \bm{\pi})$ with convex indicator functions $g = \iota_{C_1} + \iota_{C_2}$ (Eqs. (5), (10)–(12)), first-order normal-cone criticality, $\mathbb{R}_{\mathrm{an}, \exp}$-definability of $\Omega$ for semi-algebraic $(C_1, C_2)$, and the resulting nonsmooth Kurdyka–Łojasiewicz property via the Bolte–Daniilidis–Lewis o-minimal KL theorem (`PaperLib.Optimization.VariationalAnalysis.OMinimalKL`);
  - Inexact variable-metric and Euclidean forward-backward subproblem optimality conditions (Eqs. (17) and (19)), guaranteed subproblem solvability on closed nonempty convex sets, Algorithm 1 (`IsTRBCVMFBSeq`), supplementary Lemma 1 (uniform Loewner and Lipschitz bounds on bounded trajectories), supplementary Lemma 2 (block sufficient-decrease inequalities, Eqs. (A2)–(A3)), and Theorem 1 (finite-length global convergence of $(\bm{s}_k, \bm{\pi}_k)_{k \in \mathbb{N}}$ to a critical point $(\widehat{\bm{s}}, \widehat{\bm{\pi}})$ of Problem (5) and convergence of the trend estimate $\widehat{\bm{t}}_k$);
  - The Section IV-B algorithmic specialization to box constraints $C_1 = [0, 100]^N$ and the unit simplex $C_2 = \Delta_L$, proving compactness, semi-algebraicity, and that the closed-form diagonal-weighted box projection and unit-simplex projection (Section IV-B unnumbered display, `main.tex` lines 378–385) satisfy the subproblem conditions (Eqs. (17) and (19)), plus the Section IV-C decibel $\mathrm{SNR}$ and support-restricted $\mathrm{TSNR}$ metrics.
- **Out-of-scope empirical benchmarks**: The numerical Monte Carlo experiments over 200 noise realizations on synthetic chromatography Datasets A and B ($N = 200$, $L = 21$) reported in Section IV, Table I (`table_results/table_shrinked.tex`), and Section 2 of `supplementary_final.tex` are empirical simulation results rather than mathematical theorems.
- **Formalization notes**: Three mathematical discrepancies in the compiled source (the unguarded iterate domain in Eq. (14) paired with the omitted $1/q$ power in Eq. (16), the omitted trajectory boundedness hypothesis and positive lower curvature safeguard in Lemma 1 and Theorem 1, and the omitted $\gamma_{s,k}, \gamma_{\pi,k} \ge 1$ condition for exact majorant minimizers in Eqs. (17) and (19)) are documented with compiling counterexamples and amended theorems in `## Formalization Notes`.

## Section-to-Module Mapping

| Source Section / Material | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| General o-minimal & $\mathbb{R}_{\mathrm{an}, \exp}$ nonsmooth KL foundation (Bolte–Daniilidis–Lewis 2007) | `PaperLib.Optimization.VariationalAnalysis.OMinimalKL` | `VariationalAnalysis.IsDefinableEReal`, `VariationalAnalysis.exists_desingularizing_subdiffKL_of_isDefinableEReal`, `VariationalAnalysis.isSubdiffKLFun_of_isDefinableEReal`, `VariationalAnalysis.isSubdiffKLFun_of_isAnExpDefinableEReal_comp` |
| Sections I, II-A, III-A, IV-C: Observation model (Eq. (1)), zero-padded convolution, BEADS trend & data fidelity (Eqs. (3)–(4)), partial gradients & Lipschitz constants, SNR/TSNR metrics | `Papers.arxiv_2301_01514.Convolution` | `zeroPadSignal`, `convZeroPad`, `observedSignal`, `beadsHighPass`, `estimateTrend`, `dataFidelity`, `grad1DataFidelity`, `grad2DataFidelity`, `lipConst1`, `lipConst2`, `dataFidelityPoly`, `snrDb`, `tsnrDb` |
| Sections II-B, III-B.1: Smoothed $\ell_{p,\alpha}$ and $\ell_{q,\eta}$ functions (Eqs. (6)–(7)), SPOQ penalty (Eq. (8)), Condition (9), smoothness, local minimizer at $0$, trust-region majorization (Eqs. (13)–(15)) | `Papers.arxiv_2301_01514.SpoqPenalty` | `ellPAlpha`, `ellQEta`, `spoqPenalty`, `SpoqCondition`, `spoqCondition_soot`, `spoqCondition_threeQuarters`, `gradSpoqPenalty`, `exists_lipschitzWith_gradSpoqPenalty`, `isStrictLocalMin_spoqPenalty_zero`, `closedBallComplement`, `mmMetricOp`, `spoqPenalty_majorant_on_closedBallComplement`, `counterexample_unguarded_eq14_and_eq16` |
| Section III & Supplementary Section 1: Composite objective $\Omega = f + g$ (Eqs. (5), (10)–(12)), $\mathbb{R}_{\mathrm{an}, \exp}$ KL property, TR radius (Eq. (16)), subproblem conditions (Eqs. (17), (19)), Algorithm 1, Lemma 1 & Lemma 2 | `Papers.arxiv_2301_01514.Algorithm` | `smoothObj`, `indicatorObj`, `totalObj`, `zero_mem_limitingSubdiff_totalObj_iff`, `isSubdiffKLFun_totalObj`, `trRadius`, `IsSignalSubproblemSol`, `IsKernelSubproblemSol`, `IsTRBCVMFBSeq`, `exists_tr_bc_vmfb_seq`, `loewner_and_lipConst2_bounds_of_bdd`, `counterexample_unguarded_lipConst2_zero`, `sufficient_decrease_signal`, `sufficient_decrease_kernel`, `sufficient_decrease_step` |
| Section III-C, Section IV-B & Supplementary Section 1: Global convergence (Theorem 1), majorant minimizers, counterexamples, box/simplex projections (`main.tex` lines 378–385), intended-domain witness | `Papers.arxiv_2301_01514.Convergence` | `tr_bc_vmfb_converges_to_critical`, `tr_bc_vmfb_converges_of_compact`, `tr_bc_vmfb_trend_converges`, `eventually_stopping_criterion_reached`, `isSignalSubproblemSol_of_isMinOn_majorant`, `isKernelSubproblemSol_of_isMinOn_majorant`, `counterexample_unguarded_eq14_totalObj`, `counterexample_unbounded_theorem1`, `counterexample_exact_majorant_minimizer_lt_one`, `boxSet`, `unitSimplexSet`, `mem_unitSimplexSet_iff_nonneg_sum_one`, `boxClampProj`, `isSignalSubproblemSol_boxClampProj`, `isKernelSubproblemSol_unitSimplexProj`, `exists_intended_domain_pendantss_convergence_witness` |

## Formalization Notes

This document records three mathematical discrepancies identified during the Lean 4 formalization of
Paul Zheng, Emilie Chouzenoux, and Laurent Duval, *"PENDANTSS: PEnalized Norm-ratios Disentangling
Additive Noise, Trend and Sparse Spikes"* (`arXiv:2301.01514v2`, compiled files
`main.tex` and
`supplementary_final.tex`), together with compiling counterexamples
on the paper's canonical carriers satisfying all standing assumptions and the corresponding sharp
amended statements.

---

### 1. Unguarded Expansion-Point Domain in Eq. (14) and Omitted $1/q$ Exponent in Eq. (16)

- **Compiled Source Location (`arXiv:2301.01514v2`)**:
  `main.tex`, Section III-B.1 (*Signal update*), Eq. (13) (`main.tex:292–295`),
  Eq. (14) (`main.tex:297–301`), and Eq. (16) (`main.tex:314–322`).
- **Source Statement**:
  Eq. (13) defines the $\ell_q$-ball complement for $\rho \in [0, +\infty)$ by
  $$\overline{\mathcal{B}}_{q,\rho} = \left\{\bm{s} = (s_n)_{1 \le n \le N} \in \mathbb{R}^N \;\middle|\; \sum_{n=1}^N |s_n|^q \ge \rho^q \right\}.$$
  Eq. (14) states, citing [14, Prop. 2] (A. Cherni, E. Chouzenoux, L. Duval, and J.-C. Pesquet,
  *IEEE Trans. Signal Process.*, vol. 68, pp. 6070–6084, 2020), that for all
  $\bm{s} \in \overline{\mathcal{B}}_{q,\rho} \cap C_1$,
  $$\Omega(\bm{s}, \bm{\pi}_k) \le f(\bm{s}_k, \bm{\pi}_k) + (\bm{s} - \bm{s}_k)^\top \nabla_1 f(\bm{s}_k, \bm{\pi}_k) + \frac{1}{2}\|\bm{s} - \bm{s}_k\|^2_{\bm{A}_{1,\rho}(\bm{s}_k, \bm{\pi}_k)},$$
  where $\chi_{q,\rho} = (q-1)/(\eta^q + \rho^q)^{2/q}$. Eq. (16) defines the trust-region radius
  schedule for $i \in \{1, \dots, \mathcal{I}\}$ by setting $\rho_{k,1} = \sum_{n=1}^N |s_{n,k}|^q$
  for $i = 1$, $\rho_{k,i} = \theta \rho_{k,i-1}$ for $2 \le i \le \mathcal{I}-1$, and
  $\rho_{k,\mathcal{I}} = 0$ for $i = \mathcal{I}$.
- **Discrepancy Analysis**:
  In [14, Prop. 2], the quadratic majorization of $-\log \ell_{q,\eta}(\bm{s})$ around $\bm{s}_k$
  with curvature constant $\chi_{q,\rho} = (q-1)/(\eta^q + \rho^q)^{2/q}$ requires **both** the
  evaluation point $\bm{s}$ and the current iterate $\bm{s}_k$ to belong to
  $\overline{\mathcal{B}}_{q,\rho}$ (i.e., $\|\bm{s}_k\|_q \ge \rho$ as well as
  $\|\bm{s}\|_q \ge \rho$). Moreover, because Eq. (13) compares $\sum_{n=1}^N |s_n|^q$ against
  $\rho^q$, writing $\rho_{k,1} = \sum_{n=1}^N |s_{n,k}|^q$ in Eq. (16) omits the $1/q$ power
  present in [14, Eq. (20)]: whenever $\sum_{n=1}^N |s_{n,k}|^q > 1$ and $q \ge 2$,
  $$\sum_{n=1}^N |s_{n,k}|^q < \left(\sum_{n=1}^N |s_{n,k}|^q\right)^q = \rho_{k,1}^q,$$
  so $\bm{s}_k \notin \overline{\mathcal{B}}_{q,\rho_{k,1}}$, and the majorization inequality
  Eq. (14) can fail even for points $\bm{s} \in \overline{\mathcal{B}}_{q,\rho_{k,1}} \cap C_1$.
- **Compiling Lean Counterexample**:
  `Papers.arxiv_2301_01514.counterexample_unguarded_eq14_and_eq16` in
  `Papers/arxiv_2301_01514/SpoqPenalty.lean` (and its direct `totalObj` realization
  `Papers.arxiv_2301_01514.counterexample_unguarded_eq14_totalObj` in
  `Papers/arxiv_2301_01514/Convergence.lean`, with $\bm{H} = \sqrt{10^{-3}}\,\mathbf{Id}_1$,
  $\bm{y} = 0$, $\bm{\pi}_k = (1) \in \Delta_1$, and $\Lambda_1(\bm{\pi}_k) = 10^{-3}$)
  instantiates $N = 1$ with $(p, q) = (1, 2) \in (0, 2) \times [2, +\infty)$ and
  $(\alpha, \beta, \eta) = (10^{-4}, 10, 1/5) \in (0, +\infty)^3$ satisfying Condition (9)
  (`SpoqCondition 1 2 (1 / 10000) 10 (1 / 5)`, since
  $\eta^2 \alpha^{p-2} = (1/25) \cdot 10^4 = 400 > 10 = \beta^p$), $\Lambda_1 = 10^{-3}$,
  $\lambda = 1$, $\bm{s}_k = (2)$, literal initial radius $\rho_{\mathrm{raw}} = |2|^2 = 4$, and
  $\bm{s} = (4) \in \overline{\mathcal{B}}_{2,4}$, proving that
  $\bm{s}_k \notin \overline{\mathcal{B}}_{2,4}$ and that both the SPOQ majorization inequality and
  the composite objective majorization inequality Eq. (14) with
  $\bm{A}_{1,\rho_{\mathrm{raw}}}(\bm{s}_k, \bm{\pi}_k)$ are strictly violated at
  $(\bm{s}, \bm{s}_k)$.
- **Formalized statement**:
  In `Papers/arxiv_2301_01514/Algorithm.lean`, `Papers.arxiv_2301_01514.trRadius` defines the
  initial trust-region radius with the $\ell_q$ norm $\rho_{k,1} = (\sum_{n=1}^N |s_{n,k}|^q)^{1/q}$,
  which ensures $\bm{s}_k \in \overline{\mathcal{B}}_{q,\rho_{k,i}}$ for all
  $i \in \{1, \dots, \mathcal{I}\}$ when $\theta \in [0, 1]$
  (`Papers.arxiv_2301_01514.mem_closedBallComplement_trRadius`). In
  `Papers/arxiv_2301_01514/SpoqPenalty.lean`,
  `Papers.arxiv_2301_01514.spoqPenalty_majorant_on_closedBallComplement` and
  `Papers.arxiv_2301_01514.composite_majorant_on_closedBallComplement` prove Eq. (14) under the
  explicit hypothesis $\bm{s}_k \in \overline{\mathcal{B}}_{q,\rho}$ together with
  $\bm{s} \in \overline{\mathcal{B}}_{q,\rho} \cap C_1$.

---

### 2. Omitted Trajectory Boundedness Hypothesis and Positive Lower Curvature Safeguard in Lemma 1 and Theorem 1

- **Compiled Source Location (`arXiv:2301.01514v2`)**:
  `main.tex`, Section III-C (*Convergence Result*), Theorem 1 (`main.tex:358–361`), and
  `supplementary_final.tex`, Section 1 (*Proof of Theorem 1 for
  Algorithm 1*), Lemma 1 (`supplementary_final.tex:131–143`, Eq. (A1)) and line 178.
- **Source Statement**:
  Theorem 1 states: *"Let $(\bm{s}_k)_{k \in \mathbb{N}}$ and $(\bm{\pi}_k)_{k \in \mathbb{N}}$ be
  sequences generated by Alg. 1. If $(C_1, C_2)$ are semi-algebraic sets, and $\nabla f$ is
  Lipschitz on the domain of $\Omega$, then the sequence $(\bm{s}_k, \bm{\pi}_k)_{k \in \mathbb{N}}$
  converges to a critical point $(\widehat{\bm{s}}, \widehat{\bm{\pi}})$ of Problem (5)."*
  In `supplementary_final.tex`, Lemma 1 asserts the existence of
  $(\underline{\lambda}, \overline{\lambda}) \in (0, +\infty)^2$ such that for all $k \in \mathbb{N}$
  and $i \in \{1, \dots, \mathcal{I}\}$,
  $\underline{\lambda} \mathbf{Id}_N \preceq \bm{A}_{1,\rho_{k,i}}(\bm{s}_k, \bm{\pi}_k) \preceq \overline{\lambda} \mathbf{Id}_N$
  and $\underline{\lambda} \le \Lambda_2(\bm{s}_k) \le \overline{\lambda}$, and line 178 concludes
  the proof of Theorem 1 by following [16, Theorem 3.1] (E. Chouzenoux, J.-C. Pesquet, and
  A. Repetti, *J. Global Optim.*, vol. 66, no. 3, pp. 457–485, 2016).
- **Discrepancy Analysis**:
  Both [16, Theorem 3.1] (which assumes in [16, Assumption 2(ii)] or the theorem statement that
  the sequence of iterates is bounded) and the underlying abstract KL convergence framework
  (J. Bolte, S. Sabach, and M. Teboulle, *Math. Program.*, vol. 146, pp. 459–494, 2014, Theorem 1)
  require the generated trajectory $(\bm{s}_k, \bm{\pi}_k)_{k \in \mathbb{N}}$ to be **bounded**.
  Boundedness is needed both to guarantee a nonempty compact set of cluster points on which the
  uniformized KL lemma applies and to bound the quadratic partial-gradient Lipschitz constants
  $\Lambda_1(\bm{\pi}_k)$ and $\Lambda_2(\bm{s}_k)$ from above by a finite constant
  $\overline{\lambda}$ in Lemma 1. When $C_1$ is a closed, nonempty, convex, semi-algebraic set
  that is unbounded, $\nabla f$ can be globally Lipschitz on $\mathbb{R}^N \times \mathbb{R}^L$
  while $\Omega$ strictly decreases along an unbounded ray in $C_1$ and has no critical points.
  In addition, `main.tex:246` specifies $\Lambda_1(\bm{\pi})$ and $\Lambda_2(\bm{s})$ only as
  partial-gradient Lipschitz constants without an explicit formula; if one sets
  $\Lambda_2(\bm{s}) = \|\bm{H}(\cdot \ast \bm{s})\|^2$ without a positive lower safeguard
  $\Lambda_{\min} > 0$, then at $\bm{s}_k = \bm{0}_N \in [0, 100]^N$ one has
  $\Lambda_2(\bm{0}_N) = 0$, violating Lemma 1 ($\underline{\lambda} \le \Lambda_2(\bm{s}_k)$ with
  $\underline{\lambda} > 0$) and making $\Lambda_2(\bm{s}_{k+1})^{-1}$ in Section IV-B
  (`main.tex:382`) degenerate.
- **Compiling Lean Counterexamples**:
  `Papers.arxiv_2301_01514.counterexample_unbounded_theorem1` in
  `Papers/arxiv_2301_01514/Convergence.lean` constructs an instance on $\mathbb{R}^1 \times \mathbb{R}^1$
  with $\bm{H} = 0$, $\bm{y} = 0$, $\lambda = 1$, $(p, q, \alpha, \beta, \eta) = (1, 3, 1, 1, 1)$
  satisfying Condition (9) (`SpoqCondition 1 3 1 1 1`, since $q = 3 > 2$), closed nonempty convex
  semi-algebraic sets $C_1 = [2, +\infty)$ and $C_2 = \{1\}$, and step sizes
  $\gamma_{s,k} = \gamma_{\pi,k} = 1 \in [1, 2 - 1]$. For this instance, $\nabla f$ is globally
  Lipschitz on $\mathbb{R}^1 \times \mathbb{R}^1$ and a valid Algorithm 1 trajectory
  (`IsTRBCVMFBSeq`) exists, yet $\nabla \Psi(s) = s(1 - s)/((s^2 + 1)(1 + s^3)) < 0$ for all
  $s \ge 2$, so `totalObj` has no critical point anywhere in $\mathbb{R}^1 \times \mathbb{R}^1$ and
  no trajectory can converge to a critical point. Moreover,
  `Papers.arxiv_2301_01514.counterexample_unguarded_lipConst2_zero` in
  `Papers/arxiv_2301_01514/Algorithm.lean` verifies that at
  $\bm{s}_0 = (0) \in [0, 100]^1$ with $\bm{H} = \mathbf{Id}_1$ and $\Lambda_{\min} = 0$, the
  unguarded Lipschitz constant vanishes (`lipConst2 1 0 H s₀ = 0`).
- **Formalized statement**:
  In `Papers/arxiv_2301_01514/Convolution.lean`, `Papers.arxiv_2301_01514.lipConst1` and
  `Papers.arxiv_2301_01514.lipConst2` take a safeguarded lower bound $\Lambda_{\min} > 0$
  ($\max(\Lambda_{\min}, \|\bm{H} \circ \cdot\|^2)$). In `Papers/arxiv_2301_01514/Algorithm.lean`
  and `Papers/arxiv_2301_01514/Convergence.lean`,
  `Papers.arxiv_2301_01514.loewner_and_lipConst2_bounds_of_bdd` (amended Lemma 1) and
  `Papers.arxiv_2301_01514.tr_bc_vmfb_converges_to_critical` (amended Theorem 1) include the
  explicit trajectory boundedness hypothesis
  `Bornology.IsBounded (Set.range fun k ↦ (s k, π k))` and $\Lambda_{\min} > 0$. When $C_1$ and
  $C_2$ are compact semi-algebraic sets — as in the Section IV-B choice $C_1 = [0, 100]^N$ and
  $C_2 = \Delta_L$ — trajectory boundedness holds automatically
  (`Papers.arxiv_2301_01514.tr_bc_vmfb_converges_of_compact`).

---

### 3. Step-Size Condition $1 \le \gamma_{s,k}$ and $1 \le \gamma_{\pi,k}$ for Exact Majorant Minimizers

- **Compiled Source Location (`arXiv:2301.01514v2`)**:
  `main.tex`, Section III-B (*Proposed Trust-Region PENDANTSS algorithm*), Algorithm 1
  (`main.tex:264`), Eq. (14) (`main.tex:297–301`), Eq. (17) (`main.tex:324–332`), Eq. (18)
  (`main.tex:335–339`), and Eq. (19) (`main.tex:341–349`).
- **Source Statement**:
  Algorithm 1 (`main.tex:264`) requires only $(\gamma_{s,k})_{k \in \mathbb{N}} \in [\underline{\gamma}, 2 - \overline{\gamma}]$
  and $(\gamma_{\pi,k})_{k \in \mathbb{N}} \in [\underline{\gamma}, 2 - \overline{\gamma}]$ for some
  $(\underline{\gamma}, \overline{\gamma}) \in (0, +\infty)^2$. Lines 332 and 349 state that, in
  particular, a minimizer over $C_1$ of the right-hand side of Eq. (14) satisfies Eq. (17), and a
  minimizer over $C_2$ of the right-hand side of Eq. (18) satisfies Eq. (19).
- **Discrepancy Analysis**:
  First-order optimality of an exact minimizer $\bm{s}' \in C_1$ of the majorant in Eq. (14)
  (which has quadratic weight $1$, corresponding to step size $1$) yields
  $(\bm{s}' - \bm{s}_k)^\top \nabla_1 f(\bm{s}_k, \bm{\pi}_k) + \|\bm{s}' - \bm{s}_k\|^2_{\bm{A}_{1,\rho}} \le 0$.
  For this to imply the first inequality in Eq. (17), namely
  $(\bm{s}' - \bm{s}_k)^\top \nabla_1 f(\bm{s}_k, \bm{\pi}_k) + \gamma_{s,k}^{-1}\|\bm{s}' - \bm{s}_k\|^2_{\bm{A}_{1,\rho}} \le 0$,
  one needs $\gamma_{s,k}^{-1} \le 1$, i.e., $1 \le \gamma_{s,k}$ (and analogously $1 \le \gamma_{\pi,k}$
  for Eqs. (18)–(19)). This holds in the paper's Section IV-B setting $\gamma = 1.9$, whereas for
  $0 < \gamma < 1$ (e.g., $\gamma = 1/2 \in (0, 2)$) the exact minimizer of the quadratic majorant
  can strictly violate the $\gamma^{-1}$-weighted descent inequality in Eq. (17) or Eq. (19). (By
  contrast, the $\gamma$-scaled forward-backward projection update exists and solves Eq. (17) / Eq. (19)
  for all $\gamma > 0$, as formalized in `exists_isSignalSubproblemSol_of_closed_convex` and
  `exists_isKernelSubproblemSol_of_closed_convex`.)
- **Compiling Lean Counterexample**:
  `Papers.arxiv_2301_01514.counterexample_exact_majorant_minimizer_lt_one` in
  `Papers/arxiv_2301_01514/Convergence.lean` exhibits canonical Section IV-B instances with
  $\bm{H} = \mathbf{Id}_1$, $\bm{y} = (1)$, SOOT parameters $(1, 2, 1/2, 1, 1)$ satisfying
  Condition (9), $C_1 = [0, 100]^1$, $C_2 = \Delta_2$, and $\gamma_s = \gamma_\pi = 1/2 \in (0, 2)$
  where $\bm{s}' = (1/4) \in C_1$ minimizes the Eq. (14) majorant yet violates Eq. (17) for all
  $\kappa_1 \in \mathbb{R}$, and $\bm{\pi}' = (1/2, 1/2) \in C_2$ minimizes the Eq. (18) majorant yet
  violates Eq. (19) for all $\kappa_2 \in \mathbb{R}$.
- **Formalized statement**:
  In `Papers/arxiv_2301_01514/Convergence.lean`,
  `Papers.arxiv_2301_01514.isSignalSubproblemSol_of_isMinOn_majorant` and
  `Papers.arxiv_2301_01514.isKernelSubproblemSol_of_isMinOn_majorant` prove the exact-minimizer
  implications under the sharp conditions `1 ≤ γ_s` and `1 ≤ γ_π`.

## Source & Attribution

- **Title**: *PENDANTSS: PEnalized Norm-ratios Disentangling Additive Noise, Trend and Sparse Spikes*
- **Author(s)**: Paul Zheng, Emilie Chouzenoux, Laurent Duval
- **Copyright**: Copyright © 2023 Paul Zheng, Emilie Chouzenoux, Laurent Duval (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2301.01514 (`arXiv:2301.01514v2`); DOI: https://doi.org/10.1109/LSP.2023.3251891; arXiv eess.SP (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
