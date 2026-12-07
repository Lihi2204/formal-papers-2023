# An Efficient Global Algorithm for One-Bit Maximum-Likelihood MIMO Detection

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *An Efficient Global Algorithm for One-Bit Maximum-Likelihood MIMO Detection*
- **Author(s)**: Cheng-Yang Yu, Mingjie Shao, Wei-Kun Chen, Ya-Feng Liu, Wing-Kin Ma
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2306.15167 (`arXiv:2306.15167v2`); arXiv cs.IT (2023)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview and Scope

This directory contains a Lean 4 formalization of `arXiv:2306.15167v2`, which develops an exact
global optimization algorithm for one-bit maximum-likelihood (ML) multiple-input multiple-output
(MIMO) signal detection:

1. **Complex and Real-Valued One-Bit MIMO Signal Models (Section II)**:
   Models the multiuser uplink MIMO channel $\tilde{\mathbf{y}} = \tilde{\mathbf{H}}\tilde{\mathbf{x}} + \tilde{\mathbf{v}}$
   with QPSK transmit symbols $\tilde{\mathbf{x}} \in \{\pm 1 \pm \mathfrak{j}\}^{\tilde{K}}$ and
   componentwise one-bit ADC quantization
   $\tilde{\mathbf{r}} = \mathcal{Q}(\tilde{\mathbf{y}}) = \mathrm{sgn}(\Re(\tilde{\mathbf{y}})) + \mathfrak{j}\,\mathrm{sgn}(\Im(\tilde{\mathbf{y}}))$.
   Establishes the exact algebraic, quantization, constellation, SNR, and circular-complex Gaussian
   noise pushforward equivalences with the real-valued representation $\mathbf{y} = \mathbf{H}\mathbf{x} + \mathbf{v}$,
   $\mathbf{r} = \mathrm{sgn}(\mathbf{y})$ over $\mathbf{x} \in \{-1, 1\}^K$ using canonical
   `TauCeti.complexToRealPi`, `Matrix.realify`, and
   `TauCeti.Probability.properComplexGaussianMeasure`. Derives the negative log-likelihood ML
   detection objective
   $$\min_{\mathbf{x} \in \{-1, 1\}^K} f(\mathbf{x}) := -\sum_{i=1}^N \log \Phi\left(\frac{r_i \mathbf{h}_i^\top \mathbf{x}}{\sigma}\right)$$
   from the Gaussian observation probability
   $\mathbb{P}(\mathrm{sgn}(\mu + v) = r) = \Phi(r\mu / \sigma)$ using the canonical standard
   normal CDF `ProbabilityTheory.stdNormalCDF`.
2. **Supporting-Hyperplane MILP Reformulation (Section III-A)**:
   Proves differentiability, strict monotonicity of the derivative, and strict convexity of
   $-\log \Phi(z)$ on $\mathbb{R}$, proves that `antennaLossGrad` is the actual Fréchet derivative
   $\nabla g_i(\mathbf{x})$ of $g_i(\mathbf{x}) = -\log \Phi(r_i \mathbf{h}_i^\top \mathbf{x} / \sigma)$ on $\mathbb{R}^K$,
   establishes convexity of $g_i$ and the supporting linear inequality
   $$g_i(\mathbf{x}) \ge g_i(\hat{\mathbf{x}}) + \langle \nabla g_i(\hat{\mathbf{x}}), \mathbf{x} - \hat{\mathbf{x}} \rangle, \quad \nabla g_i(\mathbf{x}) = -\frac{\phi(r_i \mathbf{h}_i^\top \mathbf{x} / \sigma)}{\Phi(r_i \mathbf{h}_i^\top \mathbf{x} / \sigma)} \frac{r_i \mathbf{h}_i}{\sigma},$$
   with tightness at $\hat{\mathbf{x}} = \mathbf{x}$, and proves Fact 1 (equivalence between the ML problem,
   the nonlinear epigraph problem, and the full MILP problem over the $N \cdot 2^K$ cut set $\mathcal{C}$).
3. **Incremental Cutting-Plane Framework (Section III-B)**:
   Formalizes the relaxed MILP over $\mathcal{S} \subseteq \mathcal{C}$, Fact 2 (lower-bound property and
   exactness criterion), the exact necessary-and-sufficient solvability condition
   `CoversAllAntennas S` (with counterexample for unboundedness when an antenna is uncovered), and
   the multi-step semantics, finite-iteration bound, and end-to-end global optimality of
   Algorithm 1 (`Alg1Run`, `exists_alg1Run`).
4. **Branch-and-Bound Global Algorithm with Incremental LP Relaxations (Section III-C & Section IV)**:
   Formalizes the branch-fixed subproblems at disjoint coordinate subsets
   $(\mathcal{F}_+, \mathcal{F}_-) \subseteq \{1,\ldots,K\}$ and their continuous LP relaxations
   over $[-1, 1]^K$ and $\mathcal{S} \subseteq \mathcal{C}$, the LP lower-bound theorem, the exact compactness
   solvability characterization (`exists_isLPRelaxOptimal_iff`), the soundness and progress of
   Cases (1), (2.1), (2.2), and (3) of Algorithm 2 (Global One-Bit MIMO Detection, GOBMD),
   preservation of the global branch-and-bound invariant (`Alg2Invariant`), an explicit
   natural-number termination measure (`alg2Measure`), multi-step execution and unconditional
   finite global convergence (`Alg2Step`, `Alg2Run`, `exists_alg2Run`), and Section IV zero-forcing
   initialization $\hat{\mathbf{x}} = \mathrm{sgn}(\mathbf{H}^\dag \mathbf{r})$ using the canonical Moore-Penrose
   pseudoinverse `Matrix.pinv` with initial cut ratio $|\mathcal{S}_0| / |\mathcal{C}| = 2^{-K}$
   (`exists_alg2Run_from_zfInit`, `intendedDomain_unique_isMLOptimal`).

All results in this formalization are proved unconditionally from standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`). Two minor repairable discrepancies in the source preprint
(the missing factor $1/2$ in the display formulas for the Gaussian kernel and the omitted
antenna-coverage condition for boundedness of the relaxed MILP and LP subproblems) are documented
with formal counterexamples and sharp repairs in [Formalization Notes](#formalization-notes). The empirical Monte-Carlo
bit-error-rate, runtime, and phase-transition plots in Section IV (Figs. 1–4) are numerical
experiments; all mathematical definitions in Section IV (SNR and Euclidean norm preservation,
zero-forcing cut initialization via `Matrix.pinv`, initial constraint ratio $|\mathcal{S}_0|/|\mathcal{C}| = 2^{-K}$,
and concrete non-degenerate MIMO detection recovery) are formalized in `SignalModel.lean` and
`GlobalConvergence.lean`.

## Section-to-Module Mapping

| Paper Section | Lean Module | Key Declarations |
| :--- | :--- | :--- |
| Section II: Signal Model (`\eqref{eq:model}`, `\eqref{eq:model_real}`, `\eqref{eq:ML}`) | `Papers.arxiv_2306_15167.SignalModel` | `oneBitSgn`, `vecSgn`, `complexQuantizer`, `IsQpskVec`, `IsSignVec`, `signVecFinset`, `card_signVecFinset`, `realify_mulVec_complexToRealPi`, `complexToRealPi_unquantized_signal`, `complexToRealPi_quantized_signal`, `isSignVec_complexToRealPi_iff`, `complexSNR`, `realSNR`, `realSNR_complexToRealPi_eq`, `map_complexToRealEuclidean_complexGaussianNoise`, `prob_oneBitSgn_add_gaussianReal`, `negLogStdNormalCDF`, `antennaLoss`, `mlObjective`, `neg_log_prod_likelihood_eq_mlObjective`, `IsMLOptimal`, `exists_isMLOptimal`, `unscaledGaussianKernel_integral_ne_one`, `unscaledGaussianKernel_ne_stdNormalPDF` |
| Section III-A: An MILP Reformulation (`\eqref{eq:ML2}`, `\eqref{eq:convex}`, `\eqref{eq:ML3}`, `Fact 1`) | `Papers.arxiv_2306_15167.MILPReformulation` | `negLogStdNormalCDFDeriv`, `hasDerivAt_negLogStdNormalCDF`, `strictMono_negLogStdNormalCDFDeriv`, `strictConvexOn_negLogStdNormalCDF`, `negLogStdNormalCDF_ge_tangent`, `antennaLossGrad`, `antennaLossFDeriv`, `hasFDerivAt_antennaLoss`, `convexOn_antennaLoss`, `antennaTangentCut`, `antennaTangentCut_le_antennaLoss`, `IsEpigraphFeasible`, `IsEpigraphOptimal`, `fullCutFinset`, `card_fullCutFinset`, `IsFullMILPFeasible`, `IsFullMILPOptimal`, `isFullMILPFeasible_iff_isEpigraphFeasible`, `fact_eqv_ml_and_milp`, `exists_isFullMILPOptimal` |
| Section III-B: An Incremental Algorithmic Framework (`\eqref{eq:rel}`, `Fact 2`, `\eqref{eq:cons}`, `Algorithm 1`) | `Papers.arxiv_2306_15167.IncrementalFramework` | `IsRelaxedMILPFeasible`, `IsRelaxedMILPOptimal`, `fact_rex_lower_bound`, `fact_rex_optimal_of_ge`, `fact_rex`, `CoversAllAntennas`, `exists_isRelaxedMILPOptimal_iff`, `counterexample_relaxedMILP_unbounded_empty`, `violatedCuts`, `alg1StepUpdate`, `disjoint_violatedCuts_of_feasible`, `card_lt_card_alg1StepUpdate`, `alg1_terminates_optimal_of_empty_violatedCuts`, `Alg1Run`, `Alg1Run.optimal`, `Alg1Run.steps_le`, `exists_alg1Run` |
| Section III-C.1 & III-C.2: Subproblems, LP Relaxations, and Four-Case Analysis (`\eqref{eq:ML3r}`, `\eqref{eq:rel2}`) | `Papers.arxiv_2306_15167.BranchAndBound` | `SatisfiesBranchFix`, `IsBoxVec`, `IsSubproblemFeasible`, `IsSubproblemOptimal`, `IsLPRelaxFeasible`, `IsLPRelaxOptimal`, `lpRelax_lower_bound`, `exists_isLPRelaxOptimal_iff`, `counterexample_lpRelax_unbounded_empty`, `alg2_case1_prune_sound`, `alg2_case2_1_subproblem_optimal`, `alg2_case2_2_tighten`, `alg2_case3_exists_fractional_index`, `alg2_case3_branch_partition`, `alg2_case3_fixed_card_strict_increase`, `BranchNode` |
| Section III-C.2 & Section IV: Global Convergence, Termination, and ZF Initialization (`Algorithm 2`, Section IV) | `Papers.arxiv_2306_15167.GlobalConvergence` | `Alg2Invariant`, `alg2Invariant_init`, `alg2Invariant_case1_prune`, `alg2Invariant_case2_1_update`, `alg2Invariant_case2_2_tighten`, `alg2Invariant_case3_branch`, `alg2Invariant_empty_optimal`, `branchNodeWeight`, `alg2Measure`, `Alg2Step`, `Alg2Step.preserves_invariant`, `Alg2Step.measure_lt`, `Alg2Run`, `Alg2Run.optimal`, `Alg2Run.steps_le`, `exists_alg2Run`, `initCutFinset`, `zfInitVec`, `zfInitVec_isSignVec`, `zfInitVec_one`, `initCutFinset_card_div_fullCutFinset_card`, `exists_alg2Run_from_zfInit`, `intendedDomain_unique_isMLOptimal` |

## Formalization Notes

The compiled source `OneBitMIMO_SPAWC_revision.tex`
(`arXiv:2306.15167v2`) contains two minor, cleanly repairable mathematical discrepancies (plus one
typographical index slip noted alongside Erratum 2). Both are formalized with standard-Lean-axioms
counterexample theorems and sharp repairs, and every downstream result in the paper holds under the
repaired statements.

### 1. Missing factor $1/2$ in the standard Gaussian kernel displays (Section II & Section III-A)

- **Source locations**: `OneBitMIMO_SPAWC_revision.tex:317` and `OneBitMIMO_SPAWC_revision.tex:359`
  (`arXiv:2306.15167v2`).
- **Discrepancy**: Line 317 writes
  $\Phi(z) = \int_{-\infty}^z \frac{1}{\sqrt{2\pi}} e^{-t^2}\,dt$ and line 359 writes
  $\phi(t) = \frac{1}{\sqrt{2\pi}} e^{-t^2}$, both stating that $\Phi$ and $\phi$ are the CDF and
  PDF of the standard Gaussian distribution $\mathcal{N}(0, 1)$. Without the factor $1/2$ in the
  exponent, the kernel $\tilde{\phi}(t) = \frac{1}{\sqrt{2\pi}} e^{-t^2}$ integrates to
  $1 / \sqrt{2} \neq 1$ over $\mathbb{R}$ and differs from the standard normal density
  $\phi(t) = \frac{1}{\sqrt{2\pi}} e^{-t^2/2}$ (e.g., at $t = 1$).
- **Formal counterexamples**:
  - `Papers.arxiv_2306_15167.unscaledGaussianKernel_integral_ne_one` (`SignalModel.lean`): proves
    $\int_{-\infty}^{\infty} \frac{1}{\sqrt{2\pi}} e^{-t^2}\,dt = 1/\sqrt{2} \neq 1$.
  - `Papers.arxiv_2306_15167.unscaledGaussianKernel_ne_stdNormalPDF` (`SignalModel.lean`): proves
    $\frac{1}{\sqrt{2\pi}} e^{-1^2} \neq \phi(1)$.
- **Repair**: The formalization uses the true standard normal CDF `ProbabilityTheory.stdNormalCDF`
  and PDF `ProbabilityTheory.stdNormalPDF` ($\phi(t) = \frac{1}{\sqrt{2\pi}} e^{-t^2/2}$), under
  which the one-bit Gaussian observation likelihood
  $\mathbb{P}(\mathrm{sgn}(\mu + v) = r) = \Phi(r\mu / \sigma)$ holds verbatim
  (`Papers.arxiv_2306_15167.prob_oneBitSgn_add_gaussianReal`,
  `Papers.arxiv_2306_15167.neg_log_prod_likelihood_eq_mlObjective`).

### 2. Omitted antenna-coverage precondition on $\mathcal{S} \subseteq \mathcal{C}$ for solvability of relaxed MILP `(7)` (`\eqref{eq:rel}`) and LP `(10)` (`\eqref{eq:rel2}`) (Section III-B & Section III-C)

- **Source locations**: `OneBitMIMO_SPAWC_revision.tex:390, 440` (Problem `\eqref{eq:rel}` and
  Algorithm 1 `\label{Alg:OTF}`) and `OneBitMIMO_SPAWC_revision.tex:519, 546, 569` (Problem
  `\eqref{eq:rel2}` and Algorithm 2 `\label{Alg:OTF2}`) in `arXiv:2306.15167v2`.
- **Discrepancy**: The paper permits initializing and solving the relaxed MILP `\eqref{eq:rel}` and
  its LP relaxation `\eqref{eq:rel2}` for an arbitrary subset $\mathcal{S} \subseteq \mathcal{C}$
  and assumes that an optimal solution $(\bar{\mathbf{x}}, \bar{\mathbf{w}})$ or
  $(\mathbf{x}_{\sf LP}, \mathbf{w}_{\sf LP})$ exists at every iteration. Whenever $N \ge 1$ and
  some antenna index $i \in \{1, \ldots, N\}$ has no cut $(i, \hat{\mathbf{x}}) \in \mathcal{S}$,
  the epigraph coordinate $w_i \in \mathbb{R}$ is completely unconstrained from below, so the
  objective $\sum_{i=1}^N w_i$ is unbounded below ($-\infty$) and no finite optimal solution exists
  for `\eqref{eq:rel}` or `\eqref{eq:rel2}`.
- **Formal counterexamples**:
  - `Papers.arxiv_2306_15167.counterexample_relaxedMILP_unbounded_empty`
    (`IncrementalFramework.lean`): proves that for $N = 1$, $K = 1$, $\mathcal{S} = \varnothing$
    (which satisfies $\mathcal{S} \subseteq \mathcal{C}$), Problem `\eqref{eq:rel}` has no optimal
    solution.
  - `Papers.arxiv_2306_15167.counterexample_lpRelax_unbounded_empty` (`BranchAndBound.lean`):
    proves that for $N = 1$, $K = 1$, $\mathcal{F}_+ = \mathcal{F}_- = \varnothing$,
    $\mathcal{S} = \varnothing$, the LP relaxation `\eqref{eq:rel2}` has no optimal solution.
- **Sharp repair**: Define `CoversAllAntennas S := ∀ i : Fin N, ∃ xHat, (i, xHat) ∈ S`. We prove
  that `CoversAllAntennas S` is both **necessary and sufficient** for the existence of an optimal
  solution to the relaxed MILP `\eqref{eq:rel}`
  (`Papers.arxiv_2306_15167.exists_isRelaxedMILPOptimal_iff`) and (together with
  $\mathcal{F}_+ \cap \mathcal{F}_- = \varnothing$) to the LP relaxation `\eqref{eq:rel2}`
  (`Papers.arxiv_2306_15167.exists_isLPRelaxOptimal_iff`). Both Algorithm 1 (`exists_alg1Run`)
  and Algorithm 2 (`exists_alg2Run`) preserve `CoversAllAntennas` at every iteration, and the
  paper's Section IV zero-forcing initialization $\mathcal{S}_0 = \{(i, \hat{\mathbf{x}}_{\sf ZF})
  \mid i = 1, \ldots, N\}$ automatically satisfies `CoversAllAntennas`
  (`Papers.arxiv_2306_15167.initCutFinset_subset_and_covers`,
  `Papers.arxiv_2306_15167.exists_alg2Run_from_zfInit`).
- **Typographical note (`OneBitMIMO_SPAWC_revision.tex:500`)**: Line 500 writes that
  $\mathcal{F}_+$ and $\mathcal{F}_-$ are subsets of $\{1, 2, \ldots, N\}$ before fixing
  $x_j = \pm 1$ for $j \in \mathcal{F}_\pm$ where $\mathbf{x} \in \{-1, 1\}^K$. Since $j$ indexes
  the entries of $\mathbf{x} \in \mathbb{R}^K$, the intended index universe is $\{1, 2, \ldots, K\}$
  (`Finset (Fin K)` in `BranchAndBound.lean` and `GlobalConvergence.lean`).
