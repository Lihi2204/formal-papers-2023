# Photothermal Measurement Model for Multi-Layered Coating Systems (`arXiv:2301.10050v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization, proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), of Dimitri Rothermel and Thomas Schuster, *"Development of a photothermal measurement
model to determine layer thickness of multi-layered coating systems with unknown thermal
properties"*, `arXiv:2301.10050v1` (`math.NA`, 2023-01-24,
`thermography_multi_layers_arXiv.tex`).

## Formalization Notes

All references below refer to the compiled text of Dimitri Rothermel and Thomas Schuster,
*"Development of a photothermal measurement model to determine layer thickness of multi-layered
coating systems with unknown thermal properties"*, `arXiv:2301.10050v1` (`math.NA`, 2023-01-24,
`thermography_multi_layers_arXiv.tex`, excluding the uncompiled
`\begin{comment}...\end{comment}` block). Compiling counterexamples on positive physical coating
systems and sharp amended theorems for every item below are proved under standard Lean axioms in
[`Papers/arxiv_2301_10050/Errata.lean`](Papers/arxiv_2301_10050/Errata.lean).

---

### 1. One-Layer Phasor Real and Imaginary Parts (Section 3.3.1)

- **Source location**: Section 3.3.1 (`One-layered coatings on a substrate`), unnumbered equations
  for $\mathrm{Re}[\tilde{T}(x=0)]$ and $\mathrm{Im}[\tilde{T}(x=0)]$ immediately following Eq.
  (3.12) (`thermography_multi_layers_arXiv.tex`, lines 536–546).
- **Note**: After defining
  $$\tilde{T}(x=0) \coloneqq T_0 A_0 \frac{1 + R_1 \exp(-2\sigma_1 L_1)}{1 - R_0 R_1 \exp(-2\sigma_1 L_1)}$$
  in Eq. (3.11), the displayed component formulas for $\mathrm{Re}[\tilde{T}(x=0)]$
  and $\mathrm{Im}[\tilde{T}(x=0)]$ contain three algebraic slips:
  1. Both expressions omit the positive prefactor $T_0 A_0$.
  2. Both common denominators replace $R_0 R_1$ with $R_0^2 R_1^2$ in the first squared term,
     writing $[1 - R_0^2 R_1^2 \exp(-2 L_1/\mu_1) \cos(-2 L_1/\mu_1)]^2$ instead of
     $[1 - R_0 R_1 \exp(-2 L_1/\mu_1) \cos(-2 L_1/\mu_1)]^2$.
  3. The numerator of $\mathrm{Re}[\tilde{T}(x=0)]$ prints $-R_0^2 R_1^2 \exp(-4 L_1/\mu_1)$ in
     place of $-R_0 R_1^2 \exp(-4 L_1/\mu_1)$ and $[1 - R_1]$ in place of $(1 - R_0)$.
  (The subsequent phase-angle formula (3.14) prints the intended coefficients.)
- **Formal verification**:
  - Counterexample: [`erratum_oneLayer_re_im_counterexample`](Papers/arxiv_2301_10050/Errata.lean) exhibits a positive
    physical configuration ($k_1 = 1$, $c_1 = 1$, $k_2 = 4$, $c_2 = 1$, $e_0 = 3$, $L_1 = \pi/6$,
    $\omega = 2$, $A_0 = 2$, with $e_1 \neq e_2$ and $T_0 A_0 = 1$) for which both literal printed
    formulas differ from the real and imaginary parts of `surfacePhasor`.
  - Amended statement: [`erratum_oneLayer_re_im_repaired`](Papers/arxiv_2301_10050/Errata.lean) and
    [`oneLayer_re_phasor_eq`](Papers/arxiv_2301_10050/OneTwoLayer.lean) / [`oneLayer_im_phasor_eq`](Papers/arxiv_2301_10050/OneTwoLayer.lean) prove
    the exact component formulas with $T_0 A_0$, $R_0 R_1$, $-R_0 R_1^2$, and $(1 - R_0)$ restored.

---

### 2. One-Layer Surface Temperature Amplitude (Section 3.3.1)

- **Source location**: Section 3.3.1 (`One-layered coatings on a substrate`), Eq. (3.13)
  (`thermography_multi_layers_arXiv.tex`, lines 550–552).
- **Note**: Eq. (3.13) defines
  $A_{\tilde{T}} = \sqrt{\mathrm{Re}[\tilde{T}(x=0)]^2 + \mathrm{Im}[\tilde{T}(x=0)]^2}$ from
  Eq. (3.11), but omits the prefactor $T_0 A_0$ when writing the explicit fractional
  expression (which equals $A_{\tilde{T}} / (T_0 A_0)$, coinciding with $A_{\tilde{T}}$ only under
  the unit normalization $T_0 A_0 = 1$).
- **Formal verification**:
  - Counterexample: [`erratum_oneLayer_amplitude_counterexample`](Papers/arxiv_2301_10050/Errata.lean) exhibits a positive
    physical configuration ($k_1 = 1$, $c_1 = 1$, $k_2 = 4$, $c_2 = 1$, $e_0 = 3$, $L_1 = 1$,
    $\omega = 2$, $A_0 = 1$, with $e_1 \neq e_2$ and $T_0 A_0 = 1/2 \neq 1$) for which
    `surfaceAmplitude` differs from the unscaled right-hand side of Eq. (3.13).
  - Amended statement: [`erratum_oneLayer_amplitude_repaired`](Papers/arxiv_2301_10050/Errata.lean) and
    [`oneLayer_amplitude_eq`](Papers/arxiv_2301_10050/OneTwoLayer.lean) prove the exact amplitude formula including the
    positive prefactor $T_0 A_0$.

---

### 3. All-at-Once Optimization Scaling Identity (Section 4.2)

- **Source location**: Section 4.2 (`Unknown thermal properties and issues with all-at-once
  optimization`), unnumbered display following Eq. (4.4)
  (`thermography_multi_layers_arXiv.tex`, line 807).
- **Note**: For the thermal parameter vector
  $\mathbf{p} = (\alpha_1, \dots, \alpha_n, e_1, \dots, e_{n+1})^T \in \mathbb{R}_+^{2n+1}$, the
  text states that for every $\tilde{c} > 0$,
  $$\|F_n(\mathbf{p}, \mathbf{L}) - \bm{\varphi}_{\tilde{T}, \mathrm{meas}}\|_2 = \|F_n(\tilde{c}^2 \mathbf{p}, \tilde{c}\mathbf{L}) - \bm{\varphi}_{\tilde{T}, \mathrm{meas}}\|_2,$$
  reasoning that the thermal contrasts between layers and hence the reflection coefficients are
  identical. While subsurface inter-layer contrasts $b_j = e_{j+1}/e_j$ ($j = 1, \dots, n$) are
  invariant under $e_i \mapsto \tilde{c}^2 e_i$, the top-surface reflection coefficient
  $R_0 = (1 - e_0/e_1)/(1 + e_0/e_1)$ depends on the ambient air effusivity $e_0 > 0$, which is
  outside $\mathbf{p}$ and remains fixed. Consequently, scaling $e_1 \mapsto \tilde{c}^2 e_1$ alters
  $R_0$ and changes the predicted phase angles whenever $e_0 > 0$ and $\tilde{c} \neq 1$.
- **Formal verification**:
  - Counterexample: [`erratum_allAtOnce_scaling_counterexample`](Papers/arxiv_2301_10050/Errata.lean) exhibits a positive
    single-layer configuration ($m = 0$, $q = 1$, $e_0 = 1$, $\alpha_1 = 1$, $e_1 = 1$, $e_2 = 2$,
    $L_1 = 1$, $\omega_1 = \pi^2/8$, $\tilde{c} = \sqrt{2}$, and exact noiseless measurement
    $\bm{\varphi}_{\mathrm{meas}} = F_1(\mathbf{p}, \mathbf{L})$) where
    $\|F_1(\tilde{c}^2 \mathbf{p}, \tilde{c}\mathbf{L}) - \bm{\varphi}_{\mathrm{meas}}\|_2 > \|F_1(\mathbf{p}, \mathbf{L}) - \bm{\varphi}_{\mathrm{meas}}\|_2 = 0$.
  - Amended statements: [`erratum_allAtOnce_scaling_repaired`](Papers/arxiv_2301_10050/Errata.lean),
    [`allAtOnceMisfit_diffusivity_thickness_scaling`](Papers/arxiv_2301_10050/ForwardInverse.lean),
    [`forwardOp_joint_scaling`](Papers/arxiv_2301_10050/ForwardInverse.lean), and
    [`forwardOp_vacuum_scaling`](Papers/arxiv_2301_10050/ForwardInverse.lean) prove that exact invariance holds for any
    fixed $e_0 > 0$ under iso-effusive scaling
    $(\bm{\alpha}, \mathbf{e}, \mathbf{L}) \mapsto (\tilde{c}^2 \bm{\alpha}, \mathbf{e}, \tilde{c}\mathbf{L})$,
    under joint ambient-and-stack scaling
    $(e_0, \mathbf{p}, \mathbf{L}) \mapsto (\tilde{c}^2 e_0, \tilde{c}^2 \mathbf{p}, \tilde{c}\mathbf{L})$,
    and in the adiabatic $e_0 = 0$ limit.

---

### 4. One-Layer Wave-Train Geometric Series Indexing (Section 3.3.1)

- **Source location**: Section 3.3.1 (`One-layered coatings on a substrate`), Eq. (3.9) and
  the analogous display for $\sum_{n=0}^\infty b_n$ (`thermography_multi_layers_arXiv.tex`, lines
  468 and 505).
- **Note**: In both displays, the zeroth-order reflection term $1$ is placed inside the
  summation starting at $n = 1$:
  $$T_0 A_0 \sum_{n=1}^\infty \left(1 + R_0^n R_1^n \exp(-2 n \sigma_1 L_1)\right) = T_0 A_0 \sum_{n=0}^\infty R_0^n R_1^n \exp(-2 n \sigma_1 L_1).$$
  Because the constant term $1$ is summed over all $n \ge 1$, the left-hand series is not summable
  and its partial sums diverge in norm as $N \to \infty$, whereas the intended decomposition of the
  geometric series is $1 + \sum_{n=1}^\infty z^n = \sum_{n=0}^\infty z^n$. (In addition, line 509
  prints $T_0 A R_1$ instead of $T_0 A_0 R_1$ in the final numerator for $\sum_{n=0}^\infty b_n$.)
- **Formal verification**:
  - Counterexample: [`erratum_geometricSeries_index_counterexample`](Papers/arxiv_2301_10050/Errata.lean) proves that for
    every positive physical configuration, the series
    $\sum_{n=1}^\infty \bigl(1 + (R_0 R_1 e^{-2\sigma_1 L_1})^n\bigr)$ is not summable
    (`¬ Summable`) and its partial sums diverge to $+\infty$ in norm.
  - Amended statement: [`erratum_geometricSeries_index_repaired`](Papers/arxiv_2301_10050/Errata.lean) and
    [`oneLayer_firstSeries_eq`](Papers/arxiv_2301_10050/OneTwoLayer.lean) / [`oneLayer_secondSeries_eq`](Papers/arxiv_2301_10050/OneTwoLayer.lean)
    prove the shifted identity $1 + \sum_{n=1}^\infty z^n = \sum_{n=0}^\infty z^n = (1 - z)^{-1}$
    for $\|z\| < 1$ and verify the resulting surface temperature superposition.

## Source & Attribution

- **Title**: *Development of a photothermal measurement model to determine layer thickness of multi-layered coating systems with unknown thermal properties*
- **Author(s)**: Dimitri Rothermel, Thomas Schuster
- **Copyright**: Copyright © 2023 Dimitri Rothermel, Thomas Schuster (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2301.10050 (`arXiv:2301.10050v1`); arXiv math.NA (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all mathematical definitions, derivations, and arguments in the compiled
sections (Sections 1, 3.1, 3.2, 3.3.1, 3.3.2, 3.4, 4.1, and 4.2) of
`thermography_multi_layers_arXiv.tex` (`arXiv:2301.10050v1`) under standard Lean axioms, with zero
external megatheorems and zero open-conjecture hypotheses:

- **Compiled scope**: Sections 1, 3, and 4 are formalized in full (including a concrete positive
  four-coating-layer stack witness `fourLayerStack_witness`). Section 2 (`Motivation`) and Section 5
  (`Conclusion`) contain expository prose with no mathematical theorems or parameter tables, and the
  uncompiled `\begin{comment}...\end{comment}` block in the TeX source is outside the compiled
  paper.
- **Optimization and identifiability**: Set-valued $\mathrm{argmin}$ problems on the open positive
  orthant $\mathbb{R}_+^d$ (inverse thickness estimation $G_n$, Step 1 thermal-parameter
  calibration, and Step 2 thickness confirmation) are formalized via global minimizer predicates
  `IsMinOn` (`IsInverseMinimizer`, `IsCalibratedParams`, `IsConfirmedThickness`) paired with
  classical selectors (`inverseOp`, `calibratedParams`), with sample-split confirmation guarded by
  $k_1 < k$ (`confirmationSamples`, `confirmationError`). Global minimizer existence on $(0, \infty)$
  is proved for single-layer coatings under a strict misfit-gap condition
  (`exists_isInverseMinimizer_oneLayer_of_gap`), unconditional multi-frequency identifiability of
  single-layer thickness and diffusivity is proved whenever $e_1 \neq e_2$
  (`oneLayer_thickness_identifiable_of_all_freq`, `oneLayer_diffusivity_identifiable_of_all_freq`),
  and Step 1 known-thickness calibration is proved to break the uncountable all-at-once scaling ray
  (`allAtOnce_nonunique_minimizers`, `knownThickness_breaks_scaling_ambiguity`,
  `stepOne_breaks_allAtOnce_scaling_ray`).
- **Statement discrepancies**: Four mathematical discrepancies in compiled `arXiv:2301.10050v1` are
  documented in `## Formalization Notes` and verified with positive-carrier counterexamples and
  amended theorems in [`Errata.lean`](Papers/arxiv_2301_10050/Errata.lean).

## Module Architecture

| Module | Paper Section | Mathematical Content |
|:--- |:--- |:--- |
| [`Papers.arxiv_2301_10050.Defs`](Papers/arxiv_2301_10050/Defs.lean) | Sections 1 & 3.1–3.2 | Angular frequency $\omega$, diffusivity $\alpha$, effusivity $e$, diffusion length $\mu$, complex wavenumber $\sigma$, Fresnel reflection/transmission $R, T$, unit-disk Möbius contraction, and right-half-plane polar decomposition |
| [`Papers.arxiv_2301_10050.SemiInfinite`](Papers/arxiv_2301_10050/SemiInfinite.lean) | Section 3.1 | 1D time-harmonic heat diffusion PDE and surface heat-flux BVP in a homogeneous semi-infinite medium, spatial decay, polar representation, and $-45^\circ$ surface phase lag |
| [`Papers.arxiv_2301_10050.MultiLayer`](Papers/arxiv_2301_10050/MultiLayer.lean) | Section 3.4 | Nested effective reflection hierarchy $\Gamma_j$, backward Möbius recurrence, geometric series expansion, surface phasor/amplitude/phase, right-half-plane positivity, and polar factorization |
| [`Papers.arxiv_2301_10050.ScalingSmoothness`](Papers/arxiv_2301_10050/ScalingSmoothness.lean) | Sections 3.4 & 4 | Iso-effusive and effusivity scaling symmetries, thick-layer asymptotic reductions, $C^\infty$ smoothness on the positive thickness orthant, and 4-layer coating stack witness |
| [`Papers.arxiv_2301_10050.OneTwoLayer`](Papers/arxiv_2301_10050/OneTwoLayer.lean) | Sections 3.3.1, 3.3.2 & 3.4 | One-layer wave-train geometric series, superposition, real/imaginary/amplitude/phase formulas, unconditional multi-frequency identifiability, and two-layer effective reflection and thick-layer limit |
| [`Papers.arxiv_2301_10050.ForwardInverse`](Papers/arxiv_2301_10050/ForwardInverse.lean) | Sections 4.1 & 4.2 | Packed thermal parameter vectors, multi-frequency forward operator $F_n$, nonlinear least-squares misfit and inverse operator $G_n$, single-layer minimizer existence, and all-at-once scaling laws |
| [`Papers.arxiv_2301_10050.Calibration`](Papers/arxiv_2301_10050/Calibration.lean) | Section 4.2 | Uncountable all-at-once minimizer ray, training/confirmation sample splitting, two-step calibration and confirmation misfits, scaling-ambiguity breaking, and effusivity identifiability |
| [`Papers.arxiv_2301_10050.Errata`](Papers/arxiv_2301_10050/Errata.lean) | Sections 3.3.1 & 4.2 | Compiling counterexamples on positive physical coating configurations and amended theorems for all four compiled-source discrepancies |
| [`Papers.arxiv_2301_10050`](Papers/arxiv_2301_10050/) | Full Paper | Umbrella module re-exporting all submodules under `namespace Papers.arxiv_2301_10050` |
