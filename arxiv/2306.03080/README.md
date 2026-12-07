# Quantization of Counterexamples to Dirac's Conjecture (`arXiv:2306.03080v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Mauricio Valenzuela, *Quantization of counterexamples to Dirac's conjecture* (`arXiv:2306.03080v2`), using canonical symplectic, calculus, and measure-theoretic carriers from `Mathlib`, `TauCeti`, and `PaperLib`.

All proofs in `Papers.arxiv_2306_03080` and `PaperLib.Geometry.Symplectic.DiracBracket` are verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) without external axiomatic pillars or open-conjecture assumptions. Five localized statement discrepancies in the source preprint are documented in `## Formalization Notes`, with explicit Lean counterexamples and adjusted formulations for the classical sign/equation and quantum operator-ordering discrepancies.

## Formalization Notes

The notes below record localized statement discrepancies identified while formalizing Mauricio Valenzuela, *Quantization of counterexamples to Dirac's conjecture* (`arXiv:2306.03080v2`, `main.tex`), together with the corresponding Lean 4 counterexamples and adjusted formulations in `Papers.arxiv_2306_03080` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Alternating Sign in the Dirac Secondary Constraint Chain (`main.tex:182, 235, 348`)

- **Compiled source**: `main.tex:182` (Eq. (7)), `main.tex:235` (Eq. (16)), `main.tex:348` (Section 4).
- **Source statement**: Eq. (5) (`main.tex:172`) defines time evolution by $\dot{f} = \{f, H_T\}$, whereas Eq. (7) (`main.tex:182`) defines $c_{(n)} := \{H_T, c_{(n-1)}\}$. Under Poisson-bracket antisymmetry, $\dot{c}_{(n-1)} = \{c_{(n-1)}, H_T\} = -c_{(n)}$, so $d^n c_{(0)} / dt^n = (-1)^n c_{(n)}$. At `main.tex:235` (Eq. (16)), $\dot{p}_y = \frac{1}{2} e^{-y} p_x^2$ is equated directly to $c_{(1)}$; at `main.tex:348`, $c_{(2)}$ is printed as $-z p_x$.
- **Exact mathematics & Lean counterexamples**:
  - `Papers.arxiv_2306_03080.timeDerivConstraint_eq_neg_diracSecondaryConstraint` and `Papers.arxiv_2306_03080.iteratedDeriv_comp_eq_diracSecondaryConstraint` establish $d^n (c_0 \circ \gamma)/dt^n = (-1)^n c_{(n)} \circ \gamma$ in general.
  - For the exponential system (`main.tex:235`, Eq. (16)), `Papers.arxiv_2306_03080.diracSecondaryConstraint_exp_one` proves $c_{(1)} = -\frac{1}{2} e^{-y} p_x^2$ (while $\{p_y, H_T\} = +\frac{1}{2} e^{-y} p_x^2$ in `timeDerivConstraint_exp_zero`), and `Papers.arxiv_2306_03080.exp_secondary_sign_discrepancy` proves $c_{(1)} \neq +\frac{1}{2} e^{-y} p_x^2$ whenever $p_x \neq 0$.
  - For Cawley's system (`main.tex:348`), `Papers.arxiv_2306_03080.cawley_tertiaryConstraint_eq` proves $c_{(2)} = +z p_x$ (while $\{c_{(1)}, H_T\} = -z p_x$ in `cawley_timeDerivConstraint_one_eq`), and `Papers.arxiv_2306_03080.cawley_tertiary_sign_discrepancy` proves $c_{(2)} \neq -z p_x$ whenever $z \neq 0$ and $p_x \neq 0$.
- **Impact & repair**: The zero loci $c_{(1)} = 0$ and $c_{(2)} = 0$ are unaffected (`diracSecondaryConstraint_exp_one_eq_zero_iff` and `cawley_eom_secondary_iff_initial`), and all downstream constraint, Castellani, and solution results hold identically with the exact $(-1)^n$ sign convention.

---

### 2. Gauge-Fixed Equations of Motion for the Exponential Model (`main.tex:285`)

- **Compiled source**: `main.tex:276–290` (Eqs. (22)–(25), specifically line 285, Eq. (24)).
- **Source statement**: With gauge-fixed Hamiltonian $H_f = \frac{1}{2} e^{-a(x)} p_x^2$ (Eq. (22)) and initial condition $p_x(0) = 0$ (Eq. (23)), the paper writes the equations of motion directly in reduced form as $\dot{x} = p_x$, $\dot{p}_x = 0$ (Eq. (24)).
- **Exact mathematics & Lean counterexample**: Under the canonical Dirac bracket `{f, g}_D = ∂_x f ∂_{p_x} g - ∂_{p_x} f ∂_x g` (Eq. (21)), Hamilton's equations for $H_f$ are
  $$\dot{x} = e^{-a(x)} p_x, \qquad \dot{p}_x = \frac{1}{2} a'(x) e^{-a(x)} p_x^2$$
  (`Papers.arxiv_2306_03080.hamiltonianVectorField_expGaugeFixedHamiltonian`, `hasDerivAt_expGaugeFixed_iff`). The literal simplified vector field $(p_x, 0)$ omits the factor $e^{-a(x)}$ and the potential-like force term $\frac{1}{2} a'(x) e^{-a(x)} p_x^2$: `Papers.arxiv_2306_03080.exp_gaugeFixed_literal_eom_false` proves that for $a = \mathrm{id}$ at $(x, p_x) = (0, 1)$, the Hamiltonian vector field of $H_f$ evaluates to $(1, 1/2) \neq (1, 0)$.
- **Formalization**: Along any trajectory of the exact Dirac vector field for any differentiable gauge function $a : \mathbb{R} \to \mathbb{R}$, conservation of $H_f$ combined with the initial condition $p_x(0) = 0$ yields $H_f(x(t), p_x(t)) = 0$ for all $t$, forcing $p_x(t) = 0$ globally and hence $\dot{x} = 0$, $\dot{p}_x = 0$, and $x(t) = x(0)$ (`Papers.arxiv_2306_03080.exp_gaugeFixed_global_solution`).

---

### 3. Affine Gauge Under the Symmetrized Exponential Ordering (`main.tex:310, 319–324`)

- **Compiled source**: `main.tex:304` (Eq. (26)), `main.tex:310` (Eq. (27)), `main.tex:319–324`.
- **Source statement**: Choosing the Hermitian ordering
  $$\hat{H}_f = \frac{1}{4}\bigl(e^{-a(x)} \hat{p}_x^2 + \hat{p}_x^2 e^{-a^*(x)}\bigr)$$
  at `main.tex:310` (Eq. (27)), the paper states at `main.tex:319–324` that for any linear function $a(x)$, a physical initial state satisfying $\hat{p}_x |\psi(0)\rangle_{\mathrm{phys}} = 0$ (a complex constant $c$) has zero energy and trivial stationary evolution $\partial_t |\psi\rangle_{\mathrm{phys}} = 0$.
- **Exact mathematics & Lean counterexamples**: Because $\hat{p}_x^2 = -\hbar^2 \partial_x^2$ acts to the right of $e^{-a^*(x)}$ in the second term of Eq. (27), for any affine real gauge $a(x) = \alpha x + \beta$ on a constant state $\psi_0(x) = c$,
  $$\hat{H}_f \psi_0(x) = -\frac{1}{4} \hbar^2 \alpha^2 c\, e^{-(\alpha x + \beta)}$$
  (`Papers.arxiv_2306_03080.expHermitianHamiltonian_affine_const`). Whenever $\hbar \neq 0$, $\alpha \neq 0$, and $c \neq 0$, $\hat{H}_f \psi_0$ is nowhere zero and no constant wave function satisfies the Schrödinger equation (`Papers.arxiv_2306_03080.exp_hermitian_linear_gauge_not_zero_energy`), nor can any Schrödinger solution initialized at $\psi_0(x) = c$ have vanishing initial time derivative (`Papers.arxiv_2306_03080.exp_hermitian_linear_gauge_nonzero_time_deriv`).
- **Adjusted formulations**: Two repairs preserve zero energy and stationarity of constant physical states:
  1. Keep Eq. (27) (`expHermitianHamiltonian`) and restrict to constant gauge functions $a(x) = \beta$ (`Papers.arxiv_2306_03080.expHermitianHamiltonian_const_gauge_stationary`).
  2. Choose the symmetric sandwich operator ordering $\hat{H}_f^{\mathrm{sand}} = \frac{1}{2} \hat{p}_x e^{-a(x)} \hat{p}_x$ (`expSandwichHamiltonian`) under Eq. (26) (`main.tex:304`), which is formally Hermitian for real $a$ (`expSandwichHamiltonian_hermitian`) and annihilates every constant state for arbitrary $a : \mathbb{R} \to \mathbb{R}$ (`expSandwichHamiltonian_const_eq_zero`, `expSandwichHamiltonian_stationary`, `exp_classical_quantum_energy_agreement`).
- **Contrast with Section 4.2**: For Cawley's quantized Hamiltonian at `main.tex:410` (Eq. (48)), $\hat{z} = i\hbar \partial_{p_z}$ appears quadratically in $\hat{z}^2 a^\dagger(x, p_z)$, so $\hat{z}^2$ annihilates any affine $a(x, p_z) = \alpha x + \beta p_z + \gamma$ (`cawleyQuantumHamiltonian_affine_const`, `cawleyQuantumHamiltonian_linear_stationary`), whereas quadratic $a(x, p_z) = p_z^2$ yields nonzero energy $\frac{1}{2}\hbar^2 c$ (`cawleyQuantumHamiltonian_quad_const`, `cawleyQuantumHamiltonian_quad_not_stationary`).

---

### 4. Copy-Paste Term in Eq. (44) for Cawley's Gauge-Fixed System (`main.tex:387`)

- **Compiled source**: `main.tex:386–388` (Eqs. (43)–(44)).
- **Source statement**: With gauge-fixed Hamiltonian $H_f = p_x p_z - \frac{1}{2} a(x, p_z) z^2$ (Eq. (40)), Eq. (44) (`main.tex:387`) prints $\dot{p}_z = a z - \frac{1}{2} \frac{\partial a}{\partial p_z} z^2$.
- **Exact mathematics & Lean counterexample**: Under the canonical Dirac bracket (Eq. (42), `main.tex:381`), the $p_z$-equation of motion is $\dot{p}_z = -\frac{\partial H_f}{\partial z} = a(x, p_z) z$ (`Papers.arxiv_2306_03080.hamiltonianVectorField_cawleyGaugeFixedHamiltonian`, `hasDerivAt_cawleyGaugeFixedTraj_iff`). The extra term $-\frac{1}{2} \frac{\partial a}{\partial p_z} z^2$ is a typographical carry-over from the $\dot{z}$ equation, Eq. (43) (`main.tex:386`). For $a(x, p_z) = p_z$ at $(x, p_x, z, p_z) = (0, 0, 1, 0)$, the true $\dot{p}_z$-component is $0$ whereas $a z - \frac{1}{2} (\partial_{p_z} a) z^2 = -1/2$ (`Papers.arxiv_2306_03080.cawley_gaugeFixed_literal_pz_deriv_false`).
- **Formalization**: Using the exact equations of motion (`hasDerivAt_cawleyGaugeFixedTraj_iff`), Grönwall's inequality on $[-R, R]$ establishes global uniqueness $z(t) = 0$, $p_x(t) = 0$, $\dot{p}_z = 0$, and $x(t) = t p_{0z} + x_0$ for any $C^1$ gauge function $a$ (`Papers.arxiv_2306_03080.cawleyGaugeFixed_z_px_eq_zero_of_contDiff`, `cawleyGaugeFixed_solution`, `cawley_gaugeFixed_lift_isTotalHamiltonianTraj`), without requiring power-series analyticity.

---

### 5. Missing `= 0` in the Quantum Initial-State Condition (`main.tex:416`)

- **Compiled source**: `main.tex:416` (Eq. (49)).
- **Source statement**: The second condition in Eq. (49) at `main.tex:416` reads `\hat p_x |\psi(0)\rangle_{\hbox{\scriptsize{phys}}}` with `= 0` omitted before `\quad \hat z |\psi(0)\rangle_{\hbox{\scriptsize{phys}}} = 0`.
- **Formalization note**: Formalized with the intended equality in `Papers.arxiv_2306_03080.IsCawleyPhysicalState` (`momOpCawleyPx ℏ ψ₀ = 0 ∧ posOpCawleyZ ℏ ψ₀ = 0`), matching the surrounding text (`main.tex:414, 418`).

## Source & Attribution

- **Title**: *Quantization of counterexamples to Dirac's conjecture*
- **Author(s)**: Mauricio Valenzuela
- **Copyright**: Copyright © 2023 Mauricio Valenzuela (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2306.03080 (`arXiv:2306.03080v2`); arXiv quant-ph (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

The compiled mathematical content of `main.tex` (`arXiv:2306.03080v2`) spans Sections 1–5:

- **Section 2 (Total Hamiltonian Dynamics)**: Legendre transform, orthonormal coordinate Poisson brackets, total Hamiltonian equations of motion, forward and converse Hamiltonian least-action principles, secondary constraint chains, Cauchy-surface initial-condition equivalences (including Grönwall stability), ineffective constraints, and Castellani chain reduction — **formalized**.
- **Section 3 (Exponential Counterexample)**: $L = \frac{1}{2} e^y \dot{x}^2$, Euler–Lagrange reduction, total Hamiltonian flow vs. extended Hamiltonian gauge-away contrast, ineffective secondary constraint $c_{(1)}$, Maskawa–Nakajima gauge fixing $y - a(x) = 0$, global gauge-fixed solution, and Schrödinger quantization — **formalized** (including counterexamples and adjusted formulations for two classical sign/equation discrepancies and the Eq. (27) affine-gauge ordering discrepancy).
- **Section 4 (Cawley's Counterexample)**: $L = \dot{x}\dot{z} + \frac{1}{2} y z^2$, Euler–Lagrange reduction, secondary and tertiary constraints, Castellani reduction vs. extended Hamiltonian gauge-away contrast, Dirac-bracket gauge fixing $y - a(x, p_z) = 0$, global $C^1$ Grönwall uniqueness, and Schrödinger quantization — **formalized** (including counterexamples and adjusted formulations for the tertiary sign discrepancy and Eq. (44) copy-paste term, plus restoration of `= 0` in the physical initial condition).
- **Sections 1 and 5 (Introduction, Conclusions)**: Prose discussion of Dirac's conjecture literature and massless Rarita–Schwinger physics context; no standalone theorem statements to formalize.

## Module Structure

- [`Papers/arxiv_2306_03080/`](Papers/arxiv_2306_03080/) — Directory containing the six formalization modules below.
- [`Defs.lean`](Papers/arxiv_2306_03080/Defs.lean) — Section 2 core definitions: `primaryConstraintSurface`, `PrimaryConstrained`, `canonicalEnergy`, `totalHamiltonian`, `totalHamiltonianAction`, `IsTotalHamiltonianTraj`, `diracSecondaryConstraint`, `timeDerivConstraint`, `IsFirstClassOn`, `castellaniGenerator`, and `IsIneffectiveOn`.
- [`TotalHamiltonian.lean`](Papers/arxiv_2306_03080/TotalHamiltonian.lean) — Legendre-transform correspondence (`canonicalEnergy_eq_legendreHamiltonian_of_path`, `canonicalEnergy_eq_legendreHamiltonian`, `hamiltonianVectorField_canonical_eq`), orthonormal coordinate Poisson brackets (`stdSymplecticForm_poissonBracket_eq_sum_orthonormal`), total Hamiltonian observable evolution (`hasDerivAt_comp_of_isTotalHamiltonianTraj`), and forward/converse least-action equivalence (`hasDerivAt_totalHamiltonianAction_of_isTotalHamiltonianTraj`, `isTotalHamiltonianTraj_of_stationaryAction`).
- [`SecondaryConstraints.lean`](Papers/arxiv_2306_03080/SecondaryConstraints.lean) — Exact alternating-sign time-derivative relation (`iteratedDeriv_comp_eq_diracSecondaryConstraint`), Cauchy-surface initial-condition equivalences (`constraint_eq_zero_of_deriv_eq_zero`, `constraint_eq_zero_of_gronwall_poissonBracket`, `constraint_eq_zero_of_gronwall_mem_Icc`), ineffective-constraint Poisson vanishing (`poissonBracket_eq_zero_of_isIneffectiveOn`, `isIneffectiveOn_mul_sq`), Castellani chain collapse (`poissonBracket_castellaniGenerator_eq_primary_of_isIneffectiveOn`), and non-vacuity witnesses (`nonvacuous_totalHamiltonian_witness`, `nonvacuous_constrained_legendre_witness`).
- [`ExpCounterexample.lean`](Papers/arxiv_2306_03080/ExpCounterexample.lean) — Section 3 model (`expSymp`, `expCotangentEquiv`, `expLagrangian`, `expTotalHamiltonian`), Euler–Lagrange reduction (`expEulerLagrange_iff`), reduced dynamics (`exp_totalTraj_reduced`, `exp_totalTraj_eulerLagrange`), ineffectiveness and Castellani collapse (`isIneffectiveOn_expSecondary`, `exp_castellani_reduces`, `isTotalHamiltonianTraj_exp_gaugeShift`), extended Hamiltonian contrast (`expExtendedHamiltonian`, `exp_extendedHamiltonian_gauges_away_x`), Maskawa–Nakajima Dirac-bracket reduction (`det_constraintMatrix_expGaugeConstraints`, `diracBracket_expGaugeConstraints_eq`), global gauge-fixed solution (`exp_gaugeFixed_global_solution`), formalization notes disproofs (`exp_secondary_sign_discrepancy`, `exp_gaugeFixed_literal_eom_false`), and `nonvacuous_expCounterexample_witness`.
- [`CawleyCounterexample.lean`](Papers/arxiv_2306_03080/CawleyCounterexample.lean) — Section 4 model (`cawleySymp`, `cawleyCotangentEquiv`, `cawleyLagrangian`, `cawleyTotalHamiltonian`), Euler–Lagrange reduction (`cawleyEulerLagrange_canonical_iff`, `cawleyEulerLagrange_iff`), secondary/tertiary constraints (`cawley_secondaryConstraint_eq`, `cawley_tertiaryConstraint_eq`), ineffectiveness and Castellani reduction (`isFirstClassOn_cawley_constraints`, `cawley_castellaniGenerator_poissonBracket_eq`, `cawley_gaugeShift_isTotalHamiltonianTraj`), extended Hamiltonian contrast (`cawleyExtendedHamiltonian`, `cawley_extendedHamiltonian_gauges_away`), Dirac-bracket gauge fixing (`det_constraintMatrix_cawleyGaugeConstraints`, `diracBracket_cawleyGaugeConstraints_eq`), global Grönwall uniqueness for `C¹` gauges (`cawleyGaugeFixed_z_px_eq_zero_of_contDiff`, `cawleyGaugeFixed_solution`, `cawley_gaugeFixed_lift_isTotalHamiltonianTraj`), formalization notes disproofs (`cawley_tertiary_sign_discrepancy`, `cawley_gaugeFixed_literal_pz_deriv_false`), and `nonvacuous_cawleyCounterexample_witness`.
- [`Quantization.lean`](Papers/arxiv_2306_03080/Quantization.lean) — Schrödinger realizations for both counterexamples: commutators (`commutator_posOpX_momOpX_eq_diracBracket`, `commutator_cawley_*`, `cawley_commutators_eq_diracBracket`), formal Hermiticity (`expHermitianHamiltonian_hermitian`, `expSandwichHamiltonian_hermitian`, `cawleyQuantumHamiltonian_hermitian`), physical-state characterizations (`momOpX_eq_zero_iff`, `isCawleyPhysicalState_iff_exists_const`), Section 3.2 formalization note counterexamples (`exp_hermitian_linear_gauge_not_zero_energy`, `exp_hermitian_linear_gauge_nonzero_time_deriv`) and adjusted formulations (`expHermitianHamiltonian_const_gauge_stationary`, `expSandwichHamiltonian_stationary`), Section 4.2 affine vs. quadratic stationarity (`cawleyQuantumHamiltonian_linear_stationary`, `cawleyQuantumHamiltonian_quad_not_stationary`), classical-to-quantum links (`exp_classical_quantum_energy_agreement`, `cawley_classical_traj_quantum_link`), and `nonvacuous_quantization_witness`.
- [`PaperLib/Geometry/Symplectic/DiracBracket.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Geometry/Symplectic/DiracBracket.lean) — Reusable product symplectic Poisson decompositions (`hamiltonianVectorField_prod`, `poissonBracket_prod`), constraint matrix, Dirac bracket and vector field (`constraintMatrix`, `diracBracket`, `diracVectorField`), two-constraint formula (`diracBracket_two_constraints`), and Maskawa–Nakajima graph-gauge reduction (`diracBracket_prod_graph_gauge_eq`, `diracVectorField_prod_graph_gauge_eq`, `diracBracket_prod_real_graph_gauge_eq`, `diracVectorField_prod_real_graph_gauge_eq`).
