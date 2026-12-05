# Formalization of `arxiv-2308.07563`

## Formalization Notes

This document records three statement discrepancies in Section 3.2
(`two_d_tube_error.tex`) together with their closed-form
machine-checked counterexamples in `Papers/arxiv_2308_07563/TwoDimCounterexamples.lean`, the
amended theorems in `Papers/arxiv_2308_07563/TubularFloquetSeries.lean` and
`Papers/arxiv_2308_07563/TwoDimTubeError.lean`, and two minor typographic notes.

---

### 1. Sturm–Liouville Mode Decoupling in Theorem 3.5 (`two_d_tube_error.tex`, lines 129–138)

- **Source text (Theorem 3.5 and the mode boundary-value equation in Section 3.2)**: Fixes an arbitrary $1$-periodic
  smooth coercive scalar conductivity $a(x_1, x_2)$, defines $x_1$-parameterized unweighted
  Sturm–Liouville eigenpairs $(\varphi_i(x_2; x_1), \lambda_i(x_1))$ solving
  $-\partial_{x_2}(a(x_1, x_2) \partial_{x_2}\varphi_i) = \lambda_i(x_1) \varphi_i$, and asserts
  that solving the two-point boundary value problem
  $$-\partial_{x_1}(a \partial_{x_1}\psi_i) + \lambda_i(x_1)\psi_i = 0, \qquad
    \psi_i(\mp \delta/2, x_2) = \beta_i^\mp \varphi_i(x_2; \mp \delta/2)$$
  yields modes satisfying $-\nabla \cdot (a \nabla \psi_i) = 0$ whose sum reproduces $u_{\delta, j}$.
- **Note**: Even when $a(x_1, x_2) = a_2(x_2)$ is independent of $x_1$ (so the
  eigenfunctions $\varphi_i(x_2)$ are independent of $x_1$), solving the mode boundary-value problem produces
  $\psi_i(x_1, x_2) = \frac{\cosh(\kappa_i(x_2) x_1)}{\cosh(\kappa_i(x_2)\delta / 2)} \varphi_i(x_2)$
  with $\kappa_i(x_2) = \sqrt{\lambda_i / a_2(x_2)}$ depending on $x_2$, so $\partial_{x_2}(a_2
  \partial_{x_2}\psi_i) \neq -\lambda_i \psi_i$ due to differentiation of the $x_2$-dependent
  hyperbolic profile. Modal separation into an $x_1$-ODE requires both separability
  $a(x_1, x_2) = a_1(x_1) a_2(x_2)$ and the $a_2$-weighted eigenvalue equation
  $-(a_2 \varphi_i')' = \mu_i a_2 \varphi_i$ (so $\lambda_i(x_1) = \mu_i a_1(x_1)$ and the ratio
  $\lambda_i(x_1) / a(x_1, x_2)$ is independent of $x_2$, or $a_2 \equiv 1$ in the unweighted
  setting).
- **Machine-checked counterexample (`counterexample_unseparated_mode_bvp_not_harmonic`)**: For
  $a(x_1, x_2) = a_2(x_2) = \frac{5 + \cos(2\pi x_2)}{5 + 4\cos(2\pi x_2)} \in [4/9, 6]$,
  $\varphi(x_2) = 5\cos(2\pi x_2) + \cos(4\pi x_2)$ is an exact zero-mean $1$-periodic smooth
  eigenfunction solving $-(a_2 \varphi')' = 4\pi^2 \varphi$ on $[-1/2, 1/2]$, and
  $\psi(x_1, x_2) = \frac{\cosh(2\pi x_1 / \sqrt{a_2(x_2)})}{\cosh(\pi / \sqrt{a_2(x_2)})}\varphi(x_2)$
  solves `IsModeBVPSolution` on $[-1/2, 1/2]$ for every $x_2 \in \mathbb{R}$,
  yet $-\nabla \cdot (a \nabla \psi)(0, 0) \neq 0$; moreover, by `modeBVPSolution_unique`, no $C^2$
  family solving the mode boundary-value problem with boundary traces $\varphi(x_2)$ satisfies
  $-\nabla \cdot (a \nabla u) = 0$ on $I_1$.
- **Amended theorems (`TubularFloquetSeries.lean`)**:
  1. `separable_mode_bvp_floquet` (Amended Theorem 3.5a): proves exact ODE decoupling, global
     period-$1$ Floquet representation $(P, K)$ independent of $\delta$ and boundary data, and
     $-\nabla \cdot (a \nabla \psi) = 0$ for separable $a(x_1, x_2) = a_1(x_1) a_2(x_2)$ and
     $a_2$-weighted Sturm–Liouville eigenmodes $-(a_2 \varphi')' = \mu \, a_2 \varphi$.
  2. `layered_tubular_floquet_series` (Amended Theorem 3.5b): proves uniform and absolute
     convergence $u(x_1, x_2) = \sum_{i=0}^\infty \psi_i(x_1, x_2)$, harmonicity
     $-\nabla \cdot (a \nabla \psi_i) = 0$, and global period-$1$ Floquet representations
     $(P_i, K_i)$ for $x_2$-layered media $a(x_1, x_2) = a_1(x_1)$.

---

### 2. Off-Diagonal Entries of $\overline{a}$ and $\rho(\delta)$ (`two_d_tube_error.tex`, lines 215–217)

- **Source text**: States inside Corollary 3.6 that because the microscopic conductivity $a(x_1, x_2) I_2$
  is scalar isotropic, the off-diagonal entries of $\rho(\delta)$ and $\overline{a}$ vanish.
- **Note**: Microscopic scalar isotropy $a(x) I_2$ with $\mathbb{Z}^2$-periodic $a$ allows
  anisotropic oblique laminate directions (e.g. $x_1 + x_2$), for which the homogenized tensor
  $\overline{a}$ has strictly non-zero off-diagonal entries. Vanishing of off-diagonal entries holds
  under coordinate reflection symmetry such as $a(x_1, -x_2) = a(x_1, x_2)$.
- **Machine-checked counterexample (`counterexample_isotropic_offdiag_homogenized_nonzero`)**: For
  the smooth $1$-periodic coercive scalar conductivity
  $a(x_1, x_2) = (2 + \cos(2\pi(x_1 + x_2)))^{-1} \in [1/3, 1]$ with exact unit-cell correctors
  $\chi_0(x_1, x_2) = \chi_1(x_1, x_2) = \frac{\sin(2\pi(x_1 + x_2))}{8\pi}$, both off-diagonal
  entries satisfy $\overline{a}_{0, 1} < 0$ and $\overline{a}_{1, 0} < 0$.
- **Amended theorem (`TwoDimTubeError.lean`)**: `tubular_tensors_diagonal_of_reflection_symm`
  proves $\rho(\delta)_{0, 1} = \rho(\delta)_{1, 0} = 0$ (and hence $\overline{a}_{0, 1} =
  \overline{a}_{1, 0} = 0$) whenever $a(x_1, -x_2) = a(x_1, x_2)$.

---

### 3. Periodicity and Tensorial Structure of Centered $P(\delta)$ (`two_d_tube_error.tex`, lines 207–212, 247–250)

- **Source text (Corollary 3.6 and the error decomposition in Section 3.2)**: On the
  centered tubular domain $I_\delta = [-\delta/2, \delta/2] \times [-1/2, 1/2]$, writes
  $P(\delta) = 2 \int_0^{\delta/2} \widetilde{p}_{\mathrm{even}}(x_1)\,dx_1$ and describes $P(\delta)$
  as a $1$-periodic scalar multiple $\widetilde{P}(\delta) I_2$ of the identity matrix.
- **Note**: Because the upper limit in $2 \int_0^{\delta/2}
  \widetilde{p}_{ij,\mathrm{even}}(x_1)\,dx_1$ is $\delta/2$ while $\widetilde{p}_{ij}$ has period
  $1$ and mean zero, shifting $\delta \mapsto \delta + 1$ shifts the half-width by $1/2$, making
  centered $P(\delta)$ **$2$-periodic** in $\delta$ (whereas the uncentered integral
  $\delta \mapsto \int_0^\delta \widetilde{p}_{ij}(x_1)\,dx_1$ is $1$-periodic in $\delta$).
  Furthermore, even for reflection-symmetric media, the two diagonal components $P(\delta)_{0, 0}$
  and $P(\delta)_{1, 1}$ differ in general because $\partial_{x_1}\chi_0 \neq \partial_{x_2}\chi_1$.
- **Machine-checked counterexample (`counterexample_centered_primitive_not_one_periodic_and_not_isotropic`)**:
  For the reflection-symmetric medium $a(x_1, x_2) = (2 + \cos(2\pi x_1))^{-1}$ and its exact
  unit-cell correctors $\chi_0(x_1, x_2) = \frac{\sin(2\pi x_1)}{4\pi}$, $\chi_1 \equiv 0$, the
  centered primitive satisfies $P(1/2 + 1) \neq P(1/2)$ and $P(1/2)_{0, 0} = 0 \neq P(1/2)_{1, 1}$.
- **Amended theorem (`TwoDimTubeError.lean`)**: `tubular_resonance_error_decomposition` proves the
  exact matrix decomposition $E(\delta) = \frac{1}{\delta} P(\delta) + \frac{1}{\delta}
  \int_{-\delta/2}^{\delta/2} \zeta(x_1; \delta)\,dx_1$, the even-part formula (`two_d_tube_error.tex`, lines 247–250), exact
  $2$-periodicity $P(\delta + 2) = P(\delta)$ on centered $I_\delta$, exact $1$-periodicity of the
  uncentered primitive $\delta \mapsto \int_0^\delta \widetilde{p}_{ij}(x_1)\,dx_1$, and exact
  vanishing $E(n) = 0$ for all positive integers $n \ge 1$.

---

### 4. Minor Typographic Notes

1. **`two_d_tube_error.tex`, line 8**: Inline prose writes $I_\delta = [-\delta/2, \delta/2] \times
   [-1/2, -1/2]$ with a duplicate minus sign in the second interval; Figure 1 (`two_d_tube_error.tex`,
   line 28) and all integrals use $[-\delta/2, \delta/2] \times [-1/2, 1/2]$ (`tubularDomain δ`).
2. **`computational_cost2d.tex`, Table 1 caption** (note: `computational_cost2d.tex` is not included
   via `\input` in `cell_resonance_siam.tex`): Writes the asymptotic rate exponent in passing as
   $\min\{p + 1, q + 2\}$, whereas equation `(1.9)` (`introduction.tex`) and Theorem 3.3
   (`one_d_error.tex`) prove $\min\{p + 1, q + 3\}$ (`smoothed_harmonic_avg_error_bound`).

## Source & Attribution

- **Title**: *On the nature of the boundary resonance error in numerical homogenization and its reduction*
- **Author(s)**: Sean P. Carney, Milica Dussinger, Bjorn Engquist
- **Copyright**: Copyright © 2023 Sean P. Carney, Milica Dussinger, Bjorn Engquist (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2308.07563 (`arXiv:2308.07563v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a complete, `0`-`sorry` Lean 4 formalization of *On the nature of the
boundary resonance error in numerical homogenization and its reduction* by Sean P. Carney, Milica
Dussinger, and Bjorn Engquist (`arXiv:2308.07563v1`), proved entirely under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) with zero megatheorem axioms.

The paper analyzes the cell boundary resonance error arising when homogenized elliptic coefficients
are approximated on finite sampling domains whose sidelength $\delta$ is not an integer multiple of
the microscopic period:

1. **Averaging Kernels and Oscillatory Decay (§2 & Appendix A)**: Formalizes iterated zero-mean
   periodic primitives (`zeroMeanPrimitive`, `zeroMeanPrimitive_one_properties`, Lemma 2.2),
   introduces the negative-moment averaging kernel spaces $\mathbb{K}^{-p, q}([a, b])$ and
   $\mathbb{K}^{-p, q}([1, 2])$ (`IsAveragingKernelOn`, `IsAveragingKernel`), proves scale
   invariance under `rescaledKernel` (`isAveragingKernel_iff_rescaledKernel`), constructs polynomial
   kernels (`polynomialKernel`, `parabolicKernel`, `existsUnique_polynomial_averagingKernel`,
   `averagingKernel_nonempty`), and proves non-asymptotic oscillatory decay estimates via
   $(q+1)$-fold integration by parts and bounded-variation unit-period partitions
   (`averaging_kernel_decay_estimate`, `averaging_kernel_decay_estimate_pos`, Lemma 2.4).
2. **One-Dimensional Homogenization Resonance & Reduction (§1, §3.1)**: Formalizes the 1D
   conductivity (`IsOneDimConductivity`), true harmonic mean (`trueHarmonicAvg`), unsmoothed
   harmonic average (`incorrectHarmonicAvg`), and inverse-fluctuation primitive
   (`invFluctuationNorm`, `invFluctuationPrimitive`), proves the convergent geometric series
   expansion (`incorrect_harmonic_avg_expansion`, Lemma 3.1) and $O(\epsilon/\eta)$ error bound
   (`unsmoothed_harmonic_avg_error_bound`), proves the smoothed weighted-average decay rate
   $O((\epsilon/\eta)^{\min(p+1, q+3)})$ (`smoothedHarmonicAvg`, `weighted_harmonic_avg_series`,
   `smoothed_harmonic_avg_error_bound`, Theorem 3.3 and equation `(1.9)`), and proves the
   $O((\epsilon/\eta)^2)$ arithmetic-average decay bound (`arithmetic_harmonic_avg_second_order_bound`
   and `centered_harmonic_avg_second_order_bound`, Theorem 3.4).
3. **Two-Dimensional Tubular Resonance, Floquet Modes & Counterexamples (§3.2)**: Formulates the
   classical $C^2$ periodic cell problems on the tubular domain $I_\delta = [-\delta/2, \delta/2]
   \times [-1/2, 1/2]$ (`tubularDomain`), establishes real period-$1$ Floquet theory for
   planar Sturm–Liouville ODE systems (`FloquetMode.lean`), proves the repaired Sturm–Liouville
   mode decoupling and uniform/absolute Fourier–Floquet series theorems
   (`separable_mode_bvp_floquet`, `layered_tubular_floquet_series`, Amended Theorem 3.5), proves
   the repaired tubular resonance error decomposition and symmetry-based diagonalization
   (`tubular_resonance_error_decomposition`, `tubular_tensors_diagonal_of_reflection_symm`, Amended
   Corollary 3.6), and provides concrete 2D non-vacuity witnesses and closed-form counterexamples
   for three statement discrepancies in Section 3.2 (documented in `## Formalization Notes`).

## Module Architecture & Section Correspondence

| Module | Paper Source | Key Formalized Definitions & Theorems |
|:--- |:--- |:--- |
| `Primitives.lean` | §2 & App. A (`averaging_kernels.tex`, `appendix_proofs.tex`) | `zeroMeanPrimitive`, `zeroMeanPrimitive_one_properties` (Lemma 2.2), `continuous_zeroMeanPrimitive`, `periodic_zeroMeanPrimitive`, `bdd_zeroMeanPrimitive_one`, `supNormR_zeroMeanPrimitive_le`, `contDiff_zeroMeanPrimitive`, `iteratedDeriv_zeroMeanPrimitive` |
| `AveragingKernels.lean` | §2 (`averaging_kernels.tex`) | `IsAveragingKernelOn`, `IsAveragingKernel`, `rescaledKernel`, `isAveragingKernel_iff_rescaledKernel`, `polynomialKernel`, `parabolicKernel`, `isAveragingKernel_parabolicKernel`, `existsUnique_polynomial_averagingKernel`, `averagingKernel_nonempty` |
| `KernelDecay.lean` | §2 & App. A (`averaging_kernels.tex`, `appendix_proofs.tex`) | `upsilonIntegral`, `averaging_kernel_decay_estimate` (Lemma 2.4), `averaging_kernel_decay_estimate_pos`, `integral_kernel_inv_pow_ibp`, `abs_integral_bv_oscillatory_le` |
| `OneDimError.lean` | §1, §3.1 (`introduction.tex`, `one_d_error.tex`) | `IsOneDimConductivity`, `trueHarmonicAvg`, `invFluctuationNorm`, `invFluctuationPrimitive`, `incorrectHarmonicAvg`, `incorrect_harmonic_avg_expansion` (Lemma 3.1), `unsmoothed_harmonic_avg_error_bound`, `oneDimError_nonvacuity_witness` |
| `SmoothedError.lean` | §1, §3.1 (`introduction.tex`, `one_d_error.tex`, `second_order_decay_proof.tex`) | `smoothedHarmonicAvg`, `weighted_harmonic_avg_series`, `smoothed_harmonic_avg_error_bound` (Theorem 3.3, `(1.9)`), `arithmetic_harmonic_avg_second_order_bound` (Theorem 3.4), `centeredHarmonicAvg`, `centeredHarmonicAvg_eq_even_incorrectHarmonicAvg`, `centered_harmonic_avg_second_order_bound` |
| `FloquetMode.lean` | §3.2 (`two_d_tube_error.tex`) | `sturmLiouvilleMatrix`, `IsFloquetRepresentation`, `floquetGenSturmLiouville`, `floquetPerSturmLiouville`, `isFloquetRepresentation_sturmLiouvilleMatrix`, `IsModeBVPSolution`, `modeBVPSolution_unique`, `exists_unique_modeBVP_floquet` |
| `TubularCellBVP.lean` | §3.2 (`two_d_tube_error.tex`) | `tubularDomain` and the 2D tubular cell problem, uniqueness, and integer-width vanishing |
| `TubularFloquetSeries.lean` | §3.2 (`two_d_tube_error.tex`) | `separable_mode_bvp_floquet` (Amended Theorem 3.5a), `uniform_abs_slFourier_series_of_contDiff_two`, `layered_tubular_floquet_series` (Amended Theorem 3.5b) |
| `TwoDimTubeError.lean` | §3.2 (`two_d_tube_error.tex`) | `tubularTensorApprox`, `trueHomogenizedTensor2D`, `tubularResonanceError`, `tubularPeriodicPrimitive`, `tubularCorrectorIntegrand`, `tubular_resonance_error_decomposition` (Amended Corollary 3.6), `tubular_tensors_diagonal_of_reflection_symm` |
| `TwoDimCounterexamples.lean` | §3.2 (`two_d_tube_error.tex`, `## Formalization Notes`) | `tubular_nonvacuity_witness`, `counterexample_centered_primitive_not_one_periodic_and_not_isotropic`, `counterexample_isotropic_offdiag_homogenized_nonzero`, `counterexample_unseparated_mode_bvp_not_harmonic` |

*Note on Sections 4 and 5*: The empirical finite-element benchmark plots and timing tables in
Section 4 and the prose summary remarks in Section 5 contain no additional mathematical
propositions beyond the theorems established in Sections 2–3.

## Repaired Statements

During formalization, three statement discrepancies in Section 3.2
(`two_d_tube_error.tex`) were identified, verified via closed-form
machine-checked counterexamples in `TwoDimCounterexamples.lean`, and repaired with sharp structural
hypotheses in `TubularFloquetSeries.lean` and `TwoDimTubeError.lean`. Full mathematical details are
recorded in `## Formalization Notes`.
