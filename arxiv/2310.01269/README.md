# Nonlinear Expansions in Reproducing Kernel Hilbert Spaces (`arXiv:2310.01269v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Javad Mashreghi and William Verreault, *Nonlinear expansions in reproducing kernel Hilbert spaces*, verified strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axiomatic pillars.

## Source & Attribution

- **Title**: *Nonlinear expansions in reproducing kernel Hilbert spaces*
- **Author(s)**: Javad Mashreghi, William Verreault
- **Copyright**: Copyright © 2023 Javad Mashreghi, William Verreault (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2310.01269 (`arXiv:2310.01269v1`); DOI: https://doi.org/10.1007/s43670-023-00069-3; Sampl. Theory Signal Process. Data Anal. 21, 30 (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Conventions

- **Axioms**: Every theorem and lemma builds strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Source coverage**: Formalizes every mathematical result across Sections 2, 3, 4, 5, and 6 of `main.tex` (`arXiv:2310.01269v1`). Section 5 focuses on the Hardy–Hilbert space $H^2(\mathbb{D})$ (`p = 2`), matching the source text (`main.tex:478`; the closing prose remark at `main.tex:649` regarding Schauder bases in $H^p$ for $p \neq 2$ is a literature citation rather than a proved claim).
- **0-based indexing convention**: Multiplier sequences $\phi, b : \mathbb{N} \to \dots$ and point sequences $\lambda : \mathbb{N} \to \mathbb{C}$ are 0-indexed, with partial products $\Phi_0 = 1$, $\Phi_{n+1} = \Phi_n \phi_n$ and $B_0 = 1$, $B_{n+1} = B_n b_{\lambda_n}$. Sums $\sum_{n=0}^\infty \Phi_n Q_{\phi_n} M_{\Phi_n}^* f$ correspond to the paper's 1-indexed sums $\sum_{n=1}^\infty \Phi_{n-1} Q_{\phi_n} M_{\Phi_{n-1}}^* f$ under $n \leftrightarrow n - 1$.
- **Statement discrepancies**: Three claims in `main.tex` fail as written under the paper's standing assumptions (Section 2 RKHS idempotence `"iff"`, Section 3 Hardy idempotence `"iff"` at $b = 0$, and Section 5 Corollary 5.8 missing its telescoping boundary term). Each is accompanied by a compiling counterexample and a sharp repaired theorem; see [Formalization Notes](#formalization-notes).
- **Theorem 3.9 (`hardy_conv_two`)**: Formalized both under the compiled locally-uniform convergence hypothesis on $\mathbb{D}$ (`hardy_conv_two`, matching `main.tex:426-432`) and under the weaker pointwise convergence hypothesis (`hardy_conv_two_of_tendsto_pointwise`).

## Module Map

All paper-specific declarations live inside `namespace Papers.arxiv_2310_01269`:

- [`RKHSExpansion.lean`](Papers/arxiv_2310_01269/RKHSExpansion.lean) (Section 2):
  - Operators `rkhsP`, `rkhsQ`, one-step decomposition `rkhs_step0`, and kernel-span density `dense_span_kerFun`.
  - Idempotence sufficiency `rkhsP_idempotent_of_adjoint_kerFun`, exact equivalence `rkhsP_idempotent_iff`, `rkhsQ_idempotent_iff_rkhsP`, and finite-dimensional counterexample `rkhsP_idempotent_counterexample` (`rkhsP_idempotent_counterexample_nontrivial`).
  - Partial products `rkhsPartialProd`, iterated identities `rkhs_step1`–`rkhs_step4`, general `rkhs_partial_expansion`, and convergence theorems `rkhs_conv_one` (Theorem 2.7) and `rkhs_conv_two` (Theorem 2.9).
  - Non-vacuity witnesses `weightedHardy_rkhs_witness` and `weightedHardy_rkhs_conv_two_witness` on `Complex.WeightedHardySpace (fun _ ↦ 1)`.
- [`HardyExpansion.lean`](Papers/arxiv_2310_01269/HardyExpansion.lean) (Section 3):
  - Hardy multiplication `hardyMulOp`, analytic/co-analytic Toeplitz operators `hardyAnalyticToeplitz` and `hardyCoAnalyticToeplitz`, M. Riesz norm bound `norm_toeplitz_op_le` (3.1), analytic identity `hardyAnalyticToeplitz_eq_hardyMulOp` (3.2), co-analytic composition `hardyCoAnalyticToeplitz_comp` (3.3), and Cauchy-kernel eigenvectors `hardyCoAnalyticToeplitz_cauchyKernel`.
  - Operators `hardyP`, `hardyQ`, step identities `hardy_step0`–`hardy_step3`, inner-multiplier idempotence `hardyP_idempotent_of_isInnerElement` across all $1 < p < \infty$, general $H^p$ dichotomy `hardyP_idempotent_iff` and `hardyQ_idempotent_iff_hardyP` across all $1 < p < \infty$ (with $H^2$ specialization `hardyP_two_idempotent_iff`), and counterexample `hardyP_idempotent_counterexample` ($b = 0$).
  - General $H^p$ convergence `hardy_conv_one` (Theorem 3.8), `hardy_conv_two_of_tendsto_pointwise`, `hardy_conv_two` (Theorem 3.9), and $H^3(\mathbb{D})$ witness `hardy_conv_one_witness`.
- [`TaylorAndOuter.lean`](Papers/arxiv_2310_01269/TaylorAndOuter.lean) (Sections 4 and 6):
  - Forward shift `forwardShift` ($\mathbf{S} = T_z$) and backward shift `backwardShift` ($\mathbf{Z} = T_{\bar z}$), left-inverse `backwardShift_comp_forwardShift_eq_id`, $H^2$ adjoint `backwardShift_adjoint_two`, rank-one projection `rankOneK0`, Taylor coefficient extraction `hardyQ_hInftyCoord_backwardShift_pow`, and $H^p$ Taylor expansion `taylor_series_from_hardy_conv_one`.
  - Outer function `bOuter` ($b(z) = (z - 1)/2$), outerness `isOuterElement_bOuter`, convergence `outer_unwinding_series` / `outer_unwinding_series_factored`, shift representations `hardyAnalyticToeplitz_bOuter` / `hardyCoAnalyticToeplitz_bOuter`, and defect identity `hardyQ_bOuter_eq`.
- [`BlaschkeUnwinding.lean`](Papers/arxiv_2310_01269/BlaschkeUnwinding.lean) (Sections 5.1–5.2):
  - Single Blaschke factor `paperBlaschkeFactor`, Szegő linear relation `paperBlaschke_cauchyKernel_linear`, model-space projection `hardyQ_paperBlaschkeFactor` (5.1), partial products `blaschkeSeqPartialProd`, non-Blaschke convergence `tendsto_blaschkeSeqPartialProd_zero`, Takenaka–Malmquist orthogonal expansion `hardy_dec_ortho_nonBlaschke` (5.4) and `takenakaMalmquist_orthonormal`, and non-Blaschke unwinding `blaschke_unwinding_nonBlaschke` (Corollary 5.2, (5.3)) for entire functions.
- [`BlaschkeModelSpace.lean`](Papers/arxiv_2310_01269/BlaschkeModelSpace.lean) (Sections 5.3–5.4):
  - First-stage finite Blaschke factorization `exists_finiteBlaschke_factorization_entire` and unwinding reduction `blaschke_unwinding_first_stage` (5.7).
  - Blaschke-sequence model-space decomposition `blaschke_dec_ortho_two` (5.9) and Takenaka–Malmquist model-space characterization `modelSpace_takenakaMalmquist_orthonormal`.
  - Counterexample `cor_hp_non_blaschke_counterexample` and sharp repair `blaschke_unwinding_blaschke_repaired` for Corollary 5.8.
- Reusable library infrastructure on `Complex.DiskHardySpace p` (`PaperLib`):
  - `PaperLib.Analysis.Complex.DiskSpace.RieszProjection`: M. Riesz projection `rieszProjLp`, `rieszProj`, and norm bounds.
  - `PaperLib.Analysis.Complex.DiskSpace.CauchyKernel`: Szegő–Cauchy kernels `cauchyKernel` and span density `dense_span_cauchyKernel`.
  - `PaperLib.Analysis.Complex.DiskSpace.Toeplitz`: boundary $H^\infty$ embedding `HInftyBanachAlg.toHardyMultiplierLp`, Toeplitz operators `toeplitz`, and $H^2(\mathbb{D})$ unitary equivalence `toHardySpace`.

## Build & Verification

```bash
lake build
lake exe axioms --module Papers.arxiv_2310_01269.RKHSExpansion
lake exe axioms --module Papers.arxiv_2310_01269.TaylorAndOuter
lake exe axioms --module Papers.arxiv_2310_01269.BlaschkeModelSpace
```

## Formalization Notes

Source: Javad Mashreghi and William Verreault, *Nonlinear expansions in reproducing kernel Hilbert spaces*, `arXiv:2310.01269v1` (DOI `10.1007/s43670-023-00069-3`, compiled file `main.tex`).

Three statements in `main.tex` are false as written under the stated standing assumptions. Each is documented below alongside a formally verified counterexample and a repaired Lean 4 theorem proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Section 2 (`main.tex:144-148`): Idempotence of $P_\phi$ and $Q_\phi$ in RKHS

- **Compiled claim**: For a multiplier $\phi \in \mathcal{M}(\mathcal{H})$ of an RKHS $\mathcal{H}$ on $X$ with reproducing kernels $k_x$, the prose states that $P_\phi = M_\phi M_\phi^*$ and $Q_\phi = I - P_\phi$ are projections (idempotent) *if and only if*
  $$M_\phi^*(\phi k_x) = k_x, \qquad x \in X.$$
- **Discrepancy**: The condition $M_\phi^*(\phi k_x) = k_x$ for all $x \in X$ is sufficient for $P_\phi^2 = P_\phi$ and $Q_\phi^2 = Q_\phi$, but not necessary when $M_\phi$ fails to be injective. Specifically, $P_\phi^2 = P_\phi$ is equivalent to $(P_\phi - I) M_\phi = 0$, i.e., $M_\phi M_\phi^* M_\phi k_x = M_\phi k_x$ for all $x \in X$. Whenever $M_\phi$ is a non-trivial orthogonal projection onto a proper subspace, $P_\phi = M_\phi$ is idempotent while $M_\phi^*(\phi k_x) \neq k_x$ at points $x$ where $k_x \notin \mathrm{ran}\, M_\phi$.
- **Counterexample**: [`Papers.arxiv_2310_01269.rkhsP_idempotent_counterexample`](Papers/arxiv_2310_01269/RKHSExpansion.lean) (with non-degeneracy check `rkhsP_idempotent_counterexample_nontrivial`) instantiates $\mathcal{H} = \mathbb{C}^2$ (`EuclideanSpace ℂ (Fin 2)`) over $X = \mathrm{Fin}\, 2$ with $\phi = (1, 0)$: both $P_\phi$ and $Q_\phi$ are idempotent, $P_\phi \neq 0$, $P_\phi \neq I$, and yet $M_\phi^*(\phi k_1) = 0 \neq k_1$.
- **Repaired theorems**: [`Papers.arxiv_2310_01269.rkhsP_idempotent_of_adjoint_kerFun`](Papers/arxiv_2310_01269/RKHSExpansion.lean) (sufficiency), [`Papers.arxiv_2310_01269.rkhsP_idempotent_iff`](Papers/arxiv_2310_01269/RKHSExpansion.lean) (exact equivalence $P_\phi^2 = P_\phi \iff \forall x \in X,\, M_\phi M_\phi^* M_\phi k_x = M_\phi k_x$), and [`Papers.arxiv_2310_01269.rkhsQ_idempotent_iff_rkhsP`](Papers/arxiv_2310_01269/RKHSExpansion.lean).

---

### 2. Section 3 (`main.tex:314`): Idempotence of $P_b$ and $Q_b$ in $H^p(\mathbb{D})$

- **Compiled claim**: For $b$ in the closed unit ball of $H^\infty$ and $1 < p < \infty$, the prose states that $P_b = T_b T_{\bar b}$ and $Q_b = I - P_b$ on $H^p(\mathbb{D})$ are projections *if and only if* $b$ is an inner function.
- **Discrepancy**: Taking $b = 0$ yields $P_0 = 0$ and $Q_0 = I$, both of which are idempotent bounded projections on $H^p(\mathbb{D})$, even though $b = 0$ is not inner. For every $1 < p < \infty$, $b = 0$ is the unique exception among elements of the closed unit ball of $H^\infty$.
- **Counterexample**: [`Papers.arxiv_2310_01269.hardyP_idempotent_counterexample`](Papers/arxiv_2310_01269/HardyExpansion.lean) proves for every $1 < p < \infty$ that $P_0^2 = P_0$ and $Q_0^2 = Q_0$ while `¬ IsInnerElement 0`.
- **Repaired theorems**: [`Papers.arxiv_2310_01269.hardyP_idempotent_of_isInnerElement`](Papers/arxiv_2310_01269/HardyExpansion.lean) (inner multipliers give idempotent projections for all $1 < p < \infty$), [`Papers.arxiv_2310_01269.hardyP_idempotent_iff`](Papers/arxiv_2310_01269/HardyExpansion.lean) (sharp dichotomy on $H^p(\mathbb{D})$ for every $1 < p < \infty$: $P_b^2 = P_b \iff b = 0 \lor \mathrm{IsInnerElement}\, b$), [`Papers.arxiv_2310_01269.hardyQ_idempotent_iff_hardyP`](Papers/arxiv_2310_01269/HardyExpansion.lean), and [`Papers.arxiv_2310_01269.hardyP_two_idempotent_iff`](Papers/arxiv_2310_01269/HardyExpansion.lean) ($H^2$ specialization).

---

### 3. Section 5 (`main.tex:612-630`, Corollary 5.8): Blaschke-sequence unwinding series

- **Compiled claim**: Corollary 5.8 asserts that if $(\lambda_n)_{n \ge 1}$ is a Blaschke sequence in $\mathbb{D}$ ($\sum_{n=1}^\infty (1 - |\lambda_n|) < \infty$), $B_n(z) = \prod_{k=1}^n \frac{\lambda_k - z}{1 - \bar\lambda_k z}$, $B(z) = \prod_{n=1}^\infty \frac{|\lambda_n|}{\lambda_n}\frac{\lambda_n - z}{1 - \bar\lambda_n z}$, and $f$ is entire, then
  $$f = B T_{\bar B} f + \Big( f(\lambda_1) + \sum_{n=1}^\infty \big((T_{\bar B_n} f)(\lambda_{n+1}) - \bar\lambda_n (T_{\bar B_{n-1}} f)(\lambda_n)\big) B_n \Big)$$
  with convergence in $H^2(\mathbb{D})$.
- **Discrepancy**: In the non-Blaschke case (Corollary 5.2), rearranging the Takenaka–Malmquist orthogonal expansion
  $$\sum_{n=1}^N (1 - |\lambda_n|^2)(T_{\bar B_{n-1}} f)(\lambda_n) B_{n-1} k_{\lambda_n} = f(\lambda_1) + \sum_{n=1}^{N-1}\big((T_{\bar B_n} f)(\lambda_{n+1}) - \bar\lambda_n (T_{\bar B_{n-1}} f)(\lambda_n)\big) B_n - \bar\lambda_N (T_{\bar B_{N-1}} f)(\lambda_N) B_N$$
  drops the telescoping boundary remainder $-\bar\lambda_N (T_{\bar B_{N-1}} f)(\lambda_N) B_N$ because $B_{N-1} \to 0$ uniformly on compact subsets of $\mathbb{D}$ and $f$ is entire. In the Blaschke case, $B_N$ does not converge to $0$ on $\mathbb{D}$, so the boundary term $-\bar\lambda_N (T_{\bar B_{N-1}} f)(\lambda_N) B_N$ generally fails to vanish in the limit; omitting it shifts the limit away from $f$.
- **Counterexample**: [`Papers.arxiv_2310_01269.cor_hp_non_blaschke_counterexample`](Papers/arxiv_2310_01269/BlaschkeModelSpace.lean) takes the Blaschke sequence $\lambda_n = 1 - 2^{-(n+1)}$ ($n \ge 0$ in 0-based indexing) and the entire constant function $F(z) \equiv 1$. Every unwinding coefficient $(T_{\bar B_{n+1}} f)(\lambda_{n+1}) - \bar\lambda_n (T_{\bar B_n} f)(\lambda_n)$ vanishes identically, so every partial sum of the stated formula equals $B T_{\bar B} 1 + 1$, whose value at $0$ is $|B(0)|^2 + 1 > 1 = F(0)$; hence the stated partial sums converge to $B T_{\bar B} 1 + 1 \neq 1$.
- **Repaired theorems**: [`Papers.arxiv_2310_01269.blaschke_dec_ortho_two`](Papers/arxiv_2310_01269/BlaschkeModelSpace.lean) establishes the paper's orthogonal model-space decomposition (5.9) as stated for all $f \in H^2(\mathbb{D})$, and [`Papers.arxiv_2310_01269.blaschke_unwinding_blaschke_repaired`](Papers/arxiv_2310_01269/BlaschkeModelSpace.lean) proves $H^2(\mathbb{D})$ convergence for every $f \in H^2(\mathbb{D})$ upon retaining the telescoping boundary term $-\bar\lambda_N (T_{\bar B_N} f)(\lambda_N) B_{N+1}$ (in 0-based indexing).
