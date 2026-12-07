# Two Novel Numerical Methods for Gradient Flows: Generalizations of the Invariant Energy Quadratization Method

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Yukun Yue, *"Two novel numerical methods for gradient flows: generalizations of the Invariant Energy Quadratization method"* (`arXiv:2306.06586v1`).

## Formalization Notes

All notes below refer to compiled `main.tex` (`arXiv:2306.06586v1`).

### 1. Cumulative Chemical-Potential Bound in Corollary 2.4 (`main.tex:327–341`)

- **Statement in `arXiv:2306.06586v1` (Corollary 2.4)**:
  For fixed $N > 0$,
  $$0 \le -\sum_{n=0}^N (\mathcal{G}\mu^n, \mu^n)\Delta t \le -E^N + E^0 \le E^0.$$
- **Note**:
  1. *Step-index shift*: The IEC scheme eqs. (2.4a)–(2.4c) (`main.tex:258–272`) computes $\mu^{k+1}$ from $(\phi^k, r^k)$ for $k = 0, \dots, N-1$ and does not determine an initial $\mu^0$. Summing $(\mathcal{G}\mu^{k+1}, \mu^{k+1})\Delta t \ge E^{k+1} - E^k$ over $k = 0, \dots, N-1$ yields
     $$-\sum_{k=0}^{N-1} (\mathcal{G}\mu^{k+1}, \mu^{k+1})\Delta t \le -E^N + E^0.$$
     If an unshifted sum starting at $n = 0$ is evaluated with $\mu^0 = -\Delta \phi^0$, the bound $\le E^0$ fails even for $c(r) = \ln(1 + e^r) \ge 0$ when $\Delta t$ is large.
  2. *Nonnegativity of $E^N$*: Passing from $-E^N + E^0 \le E^0$ to the final inequality requires $E^N \ge 0$, which is guaranteed when $c(r) \ge 0$ everywhere (for example, Softplus $c(r) = \ln(1 + e^r) > 0$), but does not follow solely from convexity, strict monotonicity, $(0, \infty) \subseteq c(K)$, and global $L$-smoothness when $c$ takes negative values.
- **Formalized repairs and counterexamples (`Papers/arxiv_2306_06586/Convexification.lean`)**:
  - `iec_cumulative_dissipation_le_sub` proves the unconditional shifted telescoping bound $-\sum_{k=0}^{N-1} (\mathcal{G}\mu^{k+1}, \mu^{k+1})\Delta t \le -E^N + E^0$.
  - `iec_cumulative_dissipation_le_init_of_nonneg` proves $-\sum_{k=0}^{N-1} (\mathcal{G}\mu^{k+1}, \mu^{k+1})\Delta t \le E^0$ under $\forall s,\, 0 \le c(s)$ (instantiated for Softplus in `softplus_iec_cumulative_dissipation_le_init`).
  - `iec_cor24_unshifted_index_counterexample` exhibits a smooth periodic mode on $[0, 2\pi]^2$ (`sinCosMode2D`) with $\mu^0 = -\Delta \phi^0$ where the unshifted $n = 0$ sum exceeds $E^0$.
  - `iec_cor24_signed_convexifier_counterexample` constructs the globally $(1/4)$-smooth, strictly convex, strictly increasing convexifier `signedSoftplus r = r + Real.softplus r` (with range $\mathbb{R} \supset (0, \infty)$) and a one-step IEC trajectory on $[0, 2\pi]^2$ for which $E^1 < 0$ and $\Delta t \int_\Omega (\mu^1)^2\,dx > E^0$.

### 2. Cumulative Chemical-Potential Bound in Corollary 3.2 (`main.tex:515–529`)

- **Statement in `arXiv:2306.06586v1` (Corollary 3.2)**:
  For fixed $N > 0$,
  $$0 \le -\sum_{n=0}^N (\mathcal{G}\mu^n, \mu^n)\Delta t \le -\hat{E}^N + \hat{E}^0 \le \hat{E}^0.$$
- **Note**:
  1. *Step-index shift*: As in Corollary 2.4, the IEF scheme eqs. (3.3a)–(3.3d) (`main.tex:439–457`) updates $\mu^{k+1}$ for $k = 0, \dots, N-1$ rather than $\mu^0$, so telescoping gives $-\sum_{k=0}^{N-1} (\mathcal{G}\mu^{k+1}, \mu^{k+1})\Delta t \le -\hat{E}^N + \hat{E}^0$.
  2. *Sign of $\hat{E}^N$ for odd monomials $g(r) = r^{2k+1}$ with $k \ge 1$*: Because $g^{n+1}$ is updated linearly via $g^{n+1} - g^n = g'(r^n)(r^{n+1} - r^n)$, the linearized product $g^N r^N$ in $\hat{E}^N = \frac{1}{2}\|\nabla \phi^N\|^2 + \int_\Omega g^N r^N\,dx$ need not stay nonnegative when $k \ge 1$ (unlike $k = 0$, where $g^N = r^N$ keeps $g^N r^N = (r^N)^2 \ge 0$).
- **Formalized repairs and counterexamples (`Papers/arxiv_2306_06586/Functionalization.lean`)**:
  - `ief_cumulative_dissipation_le_sub` proves the unconditional shifted telescoping bound $-\sum_{k=0}^{N-1} (\mathcal{G}\mu^{k+1}, \mu^{k+1})\Delta t \le -\hat{E}^N + \hat{E}^0$.
  - `ief_cumulative_dissipation_le_init_of_nonneg` proves the $\le \hat{E}^0$ bound under $0 \le \hat{E}^N$, and `ief_monomial_zero_cumulative_dissipation_le_init` discharges $0 \le \hat{E}^N$ unconditionally for $k = 0$ ($g(r) = r$).
  - `ief_cor32_unshifted_index_sinCos_counterexample` shows that including $n = 0$ with $\mu^0 = -\Delta \phi^0$ on `sinCosMode2D` violates $\le \hat{E}^0$ for both $\mathcal{G} = -I$ and $\mathcal{G} = \Delta$.
  - `ief_cor32_monomial_k3_l2_counterexample` constructs an explicit one-step IEF trajectory on $[0, 2\pi]^2$ for $g(r) = r^7$ ($k = 3$, the benchmark choice in `main.tex:532, 795`) with the quartic double-well potential and $A_1 = 55/64$ where $\hat{E}^1 < 0$ and $\Delta t \int_\Omega (\mu^1)^2\,dx > \hat{E}^0$.

### 3. Minor Typographical Normalizations

- **Section 1 prose (`main.tex:153`)**: The introductory sentence writes $\mathcal{G} = I$ for the $L^2$ gradient-flow operator, whereas eq. (2.3) (`main.tex:251`), Corollary 2.4 (`main.tex:337`), eq. (3.2) (`main.tex:434`), Corollary 3.2 (`main.tex:525`), and the Allen–Cahn system eq. (4.2a) (`main.tex:618`) use the dissipative sign $\mathcal{G} = -I$ (and $-M I$ with $M \ge 0$). `GradientFlow.lean` formalizes `l2FlowOp μ = -μ` and proves `not_isDissipativeBoxOp_id` for $+I$.
- **Softplus second derivative (`main.tex:349`)**: Printed with a minus sign as $c''(r) = -\frac{e^r}{(1 + e^r)^2}$; `Convexification.lean` (`deriv_deriv_softplus`, `deriv_deriv_softplus_pos`, `deriv_deriv_softplus_le_quarter`) proves $c''(r) = +\frac{e^r}{(1 + e^r)^2} \in (0, 1/4]$.
- **Sections 2–3 notation (`main.tex:273, 407, 458`)**: Line 407 writes $A$ once for $A_1$, and lines 273 and 458 write $\frac{\delta r}{\delta Q}(\phi^n)$ for $\frac{\delta r}{\delta \phi}(\phi^n)$.
- **Section 5 SAV/C-SAV notation (`main.tex:993, 997, 1000, 1043`)**: Eq. (5.1b) prints $\sqrt{E_1(\phi^n)} + A_2$ instead of $\sqrt{E_1(\phi^n) + A_2}$, eq. (5.1c) prints $c'(r(\phi))$ instead of $2\sqrt{E_1(\phi^n) + A_2}$ (the $c(r) = r^2$ specialization), line 1000 writes $F^n = F(\phi^n)$ where eqs. (5.2b)–(5.2c) use the variational derivative $f(\phi) = \delta F / \delta \phi$, and line 1043 writes $\frac{1}{2}|\nabla\phi^n|^2$ for the $L^2(\Omega)$ Dirichlet integral $\frac{1}{2}\int_\Omega \|\nabla\phi^n\|^2\,dx$. `CSAV.lean` uses the consistent Shen–Xu–Yang denominator (`isCSAVStep_sq_iff_isSAVStep`) and parameterizes `IsCSAVStep` by a general field $F^n$ with specializations for both $f \circ \phi^n$ and $F \circ \phi^n$.

### 4. Spatial Domain and Periodic Boundary Conditions

- Sections 1–3 and 5 (`main.tex:143–153, 247–251, 311–319, 429–434, 500–512, 983–1043`) leave the spatial domain $\Omega$ and boundary conditions tacit while integrating by parts without boundary terms. Matching the periodic setting of Section 4 (`main.tex:603, 637`), the continuous and semi-discrete modules model $\Omega$ as a $d$-dimensional periodic box `euclideanBox a b` with `IsBoxPeriodic a b` fields (`GradientFlow.lean`).

## Source & Attribution

- **Title**: *Two novel numerical methods for gradient flows: generalizations of the Invariant Energy Quadratization method*
- **Author(s)**: Yukun Yue
- **Copyright**: Copyright © 2023 Yukun Yue (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2306.06586 (`arXiv:2306.06586v1`); arXiv math.NA (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All Lean declarations live in `namespace Papers.arxiv_2306_06586` and are verified with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- Formalizes every continuous PDE reformulation, semi-discrete linear scheme, Schur-complement reduction, coupled block-matrix system, unconditional unique linear solvability result, continuous and discrete modified-energy dissipation law, cumulative chemical-potential bound, concrete function family (quadratic IEQ, Softplus, exponential, polynomial, and odd monomials), Cahn–Hilliard mass conservation property, and C-SAV extension across Sections 1–5 of `arXiv:2306.06586v1`.
- Empirical floating-point error tables and simulation figures in Section 4 (`Tables 1–2` and `Figures 1–7`) report numerical experiment measurements rather than mathematical theorems and are outside theorem scope; the corresponding Allen–Cahn and Cahn–Hilliard PDEs, periodic finite-difference schemes, discrete stability/mass-conservation theorems, and the `40 × 40` periodic initial-value instantiation on `[0, 2π]²` are formalized.
- See `## Formalization Notes` for statement clarifications on Corollaries 2.4 and 3.2 (with compiling counterexamples), minor typographical normalizations, and the periodic-box domain specification.

## Module Map

- [`Papers/arxiv_2306_06586/GradientFlow.lean`](Papers/arxiv_2306_06586/GradientFlow.lean): Section 1 free-energy functionals, chemical potentials, dissipative periodic box operators (`L²` and `H⁻¹`), continuous gradient-flow energy dissipation, continuous and semi-discrete IEQ, 1D `L`-smoothness, and Section 4 Allen–Cahn and Cahn–Hilliard PDEs.
- [`Papers/arxiv_2306_06586/Convexification.lean`](Papers/arxiv_2306_06586/Convexification.lean): Section 2 Invariant Energy Convexification (IEC) continuous reformulation, semi-discrete scheme, Schur-complement elimination, Theorem 2.2 modified-energy stability, concave `L = 0` variant, Corollary 2.4 cumulative dissipation estimates and sharpness counterexamples, IEQ recovery (`c(r) = r²`, `L = 2`, `α = 1`), Softplus (`L = 1/4`) calculus, and local `L`-smoothness of `exp` and `r^k`.
- [`Papers/arxiv_2306_06586/Functionalization.lean`](Papers/arxiv_2306_06586/Functionalization.lean): Section 3 Invariant Energy Functionalization (IEF) continuous reformulation, semi-discrete scheme, Schur elimination, Theorem 3.1 modified-energy stability, Corollary 3.2 cumulative dissipation estimates and sharpness counterexamples, and odd-monomial family `g(r) = r^(2k + 1)` with IEQ recovery at `k = 0`.
- [`Papers/arxiv_2306_06586/DiscreteGrid.lean`](Papers/arxiv_2306_06586/DiscreteGrid.lean): two-dimensional `N × N` periodic finite-difference operators, discrete Green's identities, coupled `3 × 3` IEC and `4 × 4` IEF block-matrix equations, Schur-complement reductions, and unconditional unique linear solvability.
- [`Papers/arxiv_2306_06586/DiscreteBlockSchemes.lean`](Papers/arxiv_2306_06586/DiscreteBlockSchemes.lean): discrete modified-energy dissipation laws, executable multi-step trajectories for Algorithm 1 (Softplus IEC) and Algorithm 2 (odd-monomial IEF), exact discrete Cahn–Hilliard mass conservation, and the `40 × 40` periodic benchmark instantiation on `[0, 2π]²`.
- [`Papers/arxiv_2306_06586/CSAV.lean`](Papers/arxiv_2306_06586/CSAV.lean): Section 5 classical Scalar Auxiliary Variable (SAV) scheme, continuous and semi-discrete Convex Scalar Auxiliary Variable (C-SAV) reformulation and modified-energy dissipation law, quadratic SAV recovery, cumulative bounds, and `[0, 2π]²` double-well phase-field witnesses.

## Source Correspondence

| Source Reference (`arXiv:2306.06586v1`) | Lean Declarations (`Papers.arxiv_2306_06586`) |
|:--- |:--- |
| Section 1, eqs. (1.1a)–(1.1b) | `freeEnergy`, `unitFreeEnergy`, `chemicalPotential`, `IsDissipativeBoxOp`, `IsGradientFlowSolution`, `hasDerivAt_freeEnergy_of_isGradientFlowSolution` |
| Section 1, eqs. (1.2)–(1.3) (IEQ) | `ieqAux`, `ieqWeight`, `IsIEQFlowSolution`, `isIEQFlowSolution_iff_isUnitGradientFlowSolution`, `IsIEQStep`, `ieqModifiedEnergy_le_of_isIEQStep` |
| Section 2.1, eqs. (2.1)–(2.3) (IEC continuous) | `IsLSmooth1D`, `IsIECConvexifierOn`, `iecModifiedEnergy`, `IsIECFlowSolution`, `isIECFlowSolution_iff_isUnitGradientFlowSolution`, `hasDerivAt_iecModifiedEnergy_of_isIECFlowSolution` |
| Section 2.2, eqs. (2.4)–(2.5), Remark 2.1, Theorem 2.2, Remark 2.3 | `IsIECStep`, `isIECStep_iff_schurEliminated`, `iecModifiedEnergy_le_of_isIECStep`, `iecModifiedEnergy_le_of_concave`, `iecBlockMatrix`, `isUnit_iecBlockMatrix`, `existsUnique_iecBlockMatrix_mulVec` |
| Section 2.2, Corollary 2.4 | `IsIECTrajectory`, `iec_cumulative_dissipation_le_sub`, `iec_cumulative_dissipation_le_init_of_nonneg`, `iec_cor24_unshifted_index_counterexample`, `iec_cor24_signed_convexifier_counterexample` |
| Section 2.3, eqs. (2.7)–(2.8), Algorithm 1 | `isIECStep_sq_one_two_iff_isIEQStepWithWeight`, `deriv_deriv_softplus`, `isLSmooth1D_softplus`, `softplusAux`, `softplusWeight`, `alg1SoftplusTrajectory`, `alg1SoftplusTrajectory_energy_antitone` |
| Section 3.1, eqs. (3.1)–(3.2) (IEF continuous) | `iefProduct`, `iefModifiedEnergy`, `IsIEFFlowSolution`, `isIEFFlowSolution_iff_isUnitGradientFlowSolution`, `hasDerivAt_iefModifiedEnergy_of_isIEFFlowSolution` |
| Section 3.2, eqs. (3.3)–(3.5), Theorem 3.1 | `IsIEFStep`, `IsIEFStep.mu_eq_linear`, `iefModifiedEnergy_le_of_isIEFStep`, `iefBlockMatrix`, `isUnit_iefBlockMatrix`, `existsUnique_iefBlockMatrix_mulVec` |
| Section 3.2, Corollary 3.2 | `IsIEFTrajectory`, `ief_cumulative_dissipation_le_sub`, `ief_cumulative_dissipation_le_init_of_nonneg`, `ief_cor32_monomial_k3_l2_counterexample`, `ief_cor32_unshifted_index_sinCos_counterexample` |
| Section 3.3, eqs. (3.7)–(3.9), Algorithm 2 | `iefMonomial`, `iefMonomialProd`, `iefMonomialAux`, `iefMonomialWeight`, `IsIEFMonomialStep`, `isIEFStep_iefMonomial_zero_iff_isIEQStepWithWeight`, `alg2MonomialTrajectory`, `alg2MonomialTrajectory_energy_antitone` |
| Section 4, eqs. (4.1)–(4.3), (4.5) | `doubleWellPotential`, `doubleWellDeriv`, `IsAllenCahnSolution`, `IsCahnHilliardSolution`, `hasDerivAt_mass_cahnHilliardFlowOp_eq_zero`, `sec4InitialPhi40`, `sec4_benchmark_grid40_instantiation` |
| Section 5.1–5.2, eqs. (5.1)–(5.3) (SAV & C-SAV) | `bulkEnergy`, `savScalarAux`, `IsSAVStep`, `savModifiedEnergy_le_of_isSAVStep`, `csavScalarAux`, `IsCSAVFlowSolution`, `isCSAVFlowSolution_iff_isUnitGradientFlowSolution`, `IsCSAVStep`, `csavModifiedEnergy_le_of_isCSAVStep`, `isCSAVStep_sq_iff_isSAVStep` |
