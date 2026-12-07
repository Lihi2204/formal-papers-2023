# Supersymmetry and Integrability for a Class of $XY$ Central Spin Models

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of W. J. P. van Tonder and J. Links,
*"Supersymmetry and integrability for a class of $XY$ central spin models"*,
`arXiv:2303.17837v1` (2023).

## Formalization Notes

This document records mathematical discrepancies identified in the compiled source of
W. J. P. van Tonder and J. Links,
*"Supersymmetry and integrability for a class of $XY$ central spin models"*,
`arXiv:2303.17837v1` (`draft_v3.tex`), together with the
corresponding Lean 4 counterexample witnesses and amended statements.

---

### 1. Transverse Coupling Normalization in Section 2 (`draft_v3.tex`, lines 122–136)

### Source Location and Statement

In Section 2 (`draft_v3.tex`, lines 122–124, Eq. (3)), the supercharges are defined by
$$
\begin{aligned}
\mathcal{A}^+ &= S_0^-\left((\gamma + i\lambda) I
  + \sum_{j=1}^L (f_j^- S_j^x + i f_j^+ S_j^y)\right), \\
\mathcal{A}^- &= S_0^+\left((\gamma - i\lambda) I
  + \sum_{j=1}^L (f_j^- S_j^x - i f_j^+ S_j^y)\right),
\end{aligned}
$$
where $S_0^\pm = S_0^x \pm i S_0^y$ (`draft_v3.tex`, line 118) and
$f_j^\pm = \sqrt{\epsilon_j \pm \beta}$ (`draft_v3.tex`, line 116). The authors then compute
(`draft_v3.tex`, lines 128–129):
$$
\mathcal{A}^+ + \mathcal{A}^-
= 2\gamma S_0^x + 2\lambda S_0^y
  + 2\sum_{j=1}^L (f_j^- S_0^x S_j^x + f_j^+ S_0^y S_j^y)
= H - 2\mu S_0^z,
$$
where the Hamiltonian in Eq. (2) (`draft_v3.tex`, line 111) is
$$
H = B^x S_0^x + B^y S_0^y + B^z S_0^z
  + \sum_{j=1}^L (X_j S_0^x S_j^x + Y_j S_0^y S_j^y).
$$
On lines 133–135 of `draft_v3.tex`, the coupling parameters are identified as
$$
B^x = 2\gamma, \qquad B^y = 2\lambda, \qquad B^z = 2\mu, \qquad
Y_j^2 + X_j^2 = 2\epsilon_j, \qquad Y_j^2 - X_j^2 = 2\beta.
$$
For non-negative couplings $X_j, Y_j \ge 0$ (`draft_v3.tex`, line 114), the last two displayed
equations yield $X_j = \sqrt{\epsilon_j - \beta} = f_j^-$ and
$Y_j = \sqrt{\epsilon_j + \beta} = f_j^+$.

### Note

Comparing coefficients of $S_0^x S_j^x$ and $S_0^y S_j^y$ between Eq. (2) and the supercharge sum
$$
\mathcal{A}^+ + \mathcal{A}^-
= 2\gamma S_0^x + 2\lambda S_0^y
  + \sum_{j=1}^L \left(2 f_j^- S_0^x S_j^x + 2 f_j^+ S_0^y S_j^y\right)
$$
requires
$$
X_j = 2 f_j^- = 2\sqrt{\epsilon_j - \beta}, \qquad
Y_j = 2 f_j^+ = 2\sqrt{\epsilon_j + \beta}
$$
(equivalently $(Y_j / 2)^2 + (X_j / 2)^2 = 2\epsilon_j$ and
$(Y_j / 2)^2 - (X_j / 2)^2 = 2\beta$, or $Y_j^2 + X_j^2 = 8\epsilon_j$ and
$Y_j^2 - X_j^2 = 8\beta$), matching the factor of $2$ in $B^x = 2\gamma$, $B^y = 2\lambda$,
$B^z = 2\mu$. Under the unscaled identification $X_j = f_j^-$, $Y_j = f_j^+$ implied by lines
133–134, the interaction sum in $\mathcal{A}^+ + \mathcal{A}^-$ differs from $H - 2\mu S_0^z$ by
a factor of $2$.

### Lean 4 Counterexample and Amended Statements

- **Counterexample witness** (`Papers/arxiv-2303.17837/Supersymmetry.lean`,
  `Papers.arxiv_2303_17837.erratum_literal_unscaled_coupling_ne`):
  On the concrete multi-qubit central spin system `qubitCentralSpinSystem 1` on
  `QuantumInformation.QubitSpace 2` ($L = 1$) with well-formed parameters
  $\gamma = \lambda = \mu = 0$, $\beta = 1$, $\epsilon_0 = 2$ and literal positive couplings
  $X_0 = 1$, $Y_0 = \sqrt{3}$ satisfying $Y_0^2 + X_0^2 = 2\epsilon_0$ and
  $Y_0^2 - X_0^2 = 2\beta$, we prove under standard Lean axioms that
  $$
  \mathcal{A}^+ + \mathcal{A}^- \ne H_{\mathrm{lit}} - (2\mu) S_0^z.
  $$
- **Amended statements** (`Papers/arxiv-2303.17837/Defs.lean` and
  `Papers/arxiv-2303.17837/Supersymmetry.lean`):
  - `ModelParams.toCouplingParams` sets $B^x = 2\gamma$, $B^y = 2\lambda$, $B^z = 2\mu$,
    $X_j = 2 f_j^-$, and $Y_j = 2 f_j^+$.
  - `superchargePlus_add_superchargeMinus_eq_hamiltonian_sub` proves
    $\mathcal{A}^+ + \mathcal{A}^- = H - (2\mu) S_0^z$ for `p.toCouplingParams`.
  - Both the half-scaled coupling identities $(Y_j/2)^2 + (X_j/2)^2 = 2\epsilon_j$,
    $(Y_j/2)^2 - (X_j/2)^2 = 2\beta$ (`toCouplingParams_Y_sq_add_X_sq`,
    `toCouplingParams_Y_sq_sub_X_sq`) and the direct coupling identities
    $Y_j^2 + X_j^2 = 8\epsilon_j$, $Y_j^2 - X_j^2 = 8\beta$
    (`toCouplingParams_Y_sq_add_X_sq_scaled`, `toCouplingParams_Y_sq_sub_X_sq_scaled`) are proved
    explicitly.
  - All subsequent expressions in Sections 2–4 ($Q$, $Q_j^\pm$, $Q_j$, $\tilde{Q}_j$, and the Bethe
    Ansatz equations) are written directly in terms of $f_j^\pm$, $\epsilon_j$, $\beta$, $\gamma$,
    $\lambda$, $\mu$, and hold verbatim under `ModelParams.toCouplingParams`.

## Source & Attribution

- **Title**: *Supersymmetry and integrability for a class of $XY$ central spin models*
- **Author(s)**: W J P van Tonder, J Links
- **Copyright**: Copyright © 2023 W J P van Tonder, J Links (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2303.17837 (`arXiv:2303.17837v1`); arXiv nlin.SI (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) section are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions and theorems in `Papers/arxiv-2303.17837/` are formalized inside
`namespace Papers.arxiv_2303_17837` and proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with no `megatheorem` or custom axioms:

- **Section 2 (The Hamiltonian and Supersymmetry)**: Canonical spin commutation relations
  (Eq. (1)), the $XY$ central spin Hamiltonian $H$ with arbitrary magnetic field $\mathbf{B}$ on the
  spin-$1/2$ central spin $\mathbf{S}_0$ and anisotropic couplings $(X_j, Y_j)$ to $L$ arbitrary
  bath spins $\mathbf{S}_j$ (Eq. (2)), central spin reflection symmetries $U_\alpha = 2 S_0^\alpha$
  with $U_z H(B^x, B^y, B^z, X, Y) U_z = H(-B^x, -B^y, B^z, -X, -Y) = -H(B^x, B^y, -B^z, X, Y)$,
  the concrete $(L+1)$-qubit realization on `QuantumInformation.QubitSpace (L + 1)` from
  `PaperLib.LinearAlgebra.QuantumInformation.Basic` with anti-linear PT symmetry $\Theta$ giving
  same-Hamiltonian $E \leftrightarrow -E$ spectral pairing, the parameter constraints
  $f_j^\pm = \sqrt{\epsilon_j \pm \beta}$, $B^x = 2\gamma$, $B^y = 2\lambda$, $B^z = 2\mu$, and
  $X_j = 2 f_j^-$, $Y_j = 2 f_j^+$ (see `## Formalization Notes` for the transverse coupling factor-of-$2$
  normalization), the nilpotent supercharges $\mathcal{A}^\pm$ (Eq. (3)) satisfying
  $(\mathcal{A}^\pm)^2 = 0$ and $S_0^z \mathcal{A}^\pm = -\mathcal{A}^\pm S_0^z$, the decomposition
  $\mathcal{A}^+ + \mathcal{A}^- = H - 2\mu S_0^z$, the supersymmetric square
  $H^2 = \mu^2 I + (\mathcal{A}^+ + \mathcal{A}^-)^2 = \mu^2 I + \{\mathcal{A}^+, \mathcal{A}^-\}
  = (\gamma^2 + \lambda^2 + \mu^2) I + Q$ (Eq. (4)), the $\mathfrak{sl}(1\mid 1)$ superalgebra
  conservation $[H^2 - \mu^2 I, \mathcal{A}^\pm] = 0$, boson/fermion superpartner pairing, and
  non-negativity of the spectrum of $H^2 - \mu^2 I$ for arbitrary self-adjoint bath spins (and
  instantiated on `QubitSpace (L + 1)`).
- **Section 3 (Integrability)**: The four scalar partial-fraction identities for $f_j^\pm$, the
  generalized Gaudin operators $Q_j^\pm$ (Eq. (5)) and their mutual commutativity
  $[Q_j^\pm, Q_k^\pm] = 0$ for arbitrary bath spins, the central-spin chiral projections
  $P_\pm = \tfrac{1}{2}(I \pm 2 S_0^z)$, the conserved operators $Q_j$ in both chiral-projection
  form (Eq. (6)) and explicit form (Eq. (7)), mutual commutativity $[Q_j, Q_k] = 0$, the weighted
  sum $Q = \sum_{j=1}^L f_j^+ f_j^- Q_j$, and conservation $[Q, Q_j] = [H^2, Q_j] = 0$.
- **Section 4 (Bethe Ansatz Solution for a Bath of Spin-$1/2$ Particles)**: The modified conserved
  operators $\tilde{Q}_j$ (Eq. (8)) and their spin-$1/2$ bath reduction, a first-principles proof of
  the operator quadratic identities for $\tilde{Q}_j^2$ and derivation of the complex eigenvalue
  quadratic relations (Eq. (9)) for simultaneous eigenstates, the parameters
  $\alpha_\pm = \tfrac{1}{2}(L + 1 \pm 1)$ and complex eigenvalue parametrization $\tilde{q}_j$
  (Eq. (10)), the monic degree-$L$ polynomials $Q(u) = \prod_{j=1}^L (u - v_j) \in \mathbb{C}[X]$
  and $P(u) = \prod_{j=1}^L (u - \epsilon_j) \in \mathbb{C}[X]$, the logarithmic derivative
  $Q'(u)/Q(u)$, explicit Eq. (10) homogeneous linear system solvability and complex root extraction
  via algebraic closure of $\mathbb{C}$ (including degree-drop factorization for Footnote 1), the
  rational transformation to $S(u)$ and equivalence $\tilde{q}_j^2 = \mathrm{RHS}_j \iff
  S(\epsilon_j) = 0$, continuity and boundary evaluations $S(\pm \beta)$ on the rational-function
  domain, the polynomial factorization $Q(u)S(u) = f(u)P(u)$ in $\mathbb{C}[X]$ with linear
  polynomial $f(u) = \tfrac{1}{2}((\alpha_\pm^2 \beta - 2\lambda^2)\tfrac{Q(\beta)}{P(\beta)}(u+\beta)
  - (\alpha_\pm^2 \beta + 2\gamma^2)\tfrac{Q(-\beta)}{P(-\beta)}(u-\beta))$, the residue
  derivation of the complex Bethe Ansatz equations (Eq. (11)), the Lagrange interpolation identity
  for $P(u) - Q(u)$ and summed Bethe equation (Eq. (12)), the closed-form eigenvalue $\mathcal{Q}$
  and energy squared $E^2$ (Eq. (13)), the continuous isotropic $XX$ limit
  $(\beta, \gamma, \lambda) \to (0, 0, 0)$ for both Eq. (11) (reducing to the dark/bright $XX$
  Bethe Ansatz equations) and Eq. (13) (yielding dark $E^2 = \mu^2$ and bright
  $E^2 = \mu^2 - 2\sum_l v_l + \sum_j \epsilon_j$), and a concrete non-degenerate $L = 2$
  multi-qubit joint non-vacuity witness on `QubitSpace 3` with complex-conjugate Bethe roots
  $v = (4 + 2i, 4 - 2i)$.

Section 5 (*Discussion*) consists of qualitative outlook and future-work remarks with no additional
theorems.

## Module Mapping

| Module | Paper Section(s) | Key Contents |
|:--- |:--- |:--- |
| `Papers/arxiv-2303.17837/Defs.lean` | Sections 2–4 | `SpinAxis`, `leviCivita`, `CentralSpinSystem`, `IsSpinHalfBath`, `CouplingParams`, `hamiltonian`, `ModelParams`, `superchargePlus`, `superchargeMinus`, `operatorQ`, `gaudinPlus`, `gaudinMinus`, `conservedQ`, `conservedQExplicit`, `modifiedConservedQ`, `QuadraticEigenvalueRelation`, `alphaPlus`, `alphaMinus`, `alphaParam`, `paramEigenvalue`, `bethePolyQ`, `bethePolyP`, `betheRatS`, `bethePolyQS`, `betheLinearF`, `BetheAnsatzEquation`, `SummedBetheEquation`, `eigenvalueQ`, `eigenvalueQParam`, `energySqFormula` |
| `Papers/arxiv-2303.17837/QubitModel.lean` | Sections 2 & 4 | Multi-qubit realization `qubitSpinOp`, `qubitCentralSpinSystem`, `qubitCentralSpinSystem_isSpinHalfBath`, anti-linear PT operator `qubitPTMap`, same-Hamiltonian $\pm E$ pairing `qubit_spectrum_pairing_neg_eigenvalue`, and Hilbert-space supercharge adjointness / positivity |
| `Papers/arxiv-2303.17837/Symmetries.lean` | Sections 2 & 4 | Central spin-$1/2$ Pauli and ladder algebra, `centralReflection`, unitary coupling-sign conjugations for $U_x, U_y, U_z$, and `spectrum_pairing_neg_eigenvalue` |
| `Papers/arxiv-2303.17837/Supersymmetry.lean` | Section 2 | Supercharge nilpotency and chirality, $\mathcal{A}^+ + \mathcal{A}^- = H - 2\mu S_0^z$, coupling formalization note counterexample and repair, $H^2 = \mu^2 I + \{\mathcal{A}^+, \mathcal{A}^-\} = (\gamma^2 + \lambda^2 + \mu^2)I + Q$, $[H^2 - \mu^2 I, \mathcal{A}^\pm] = 0$, superpartner pairing, and non-negativity of $H^2 - \mu^2 I$ for arbitrary self-adjoint bath spins (and on `QubitSpace (L + 1)`) |
| `Papers/arxiv-2303.17837/GaudinAlgebra.lean` | Section 3 | Four scalar partial-fraction identities for $f_j^\pm$, two-site and three-site commutator cancellations, and $[Q_j^+, Q_k^+] = [Q_j^-, Q_k^-] = 0$ |
| `Papers/arxiv-2303.17837/Integrability.lean` | Sections 3 & 4 | Chiral projections $P_\pm$, equivalence of Eqs. (6) and (7) for $Q_j$, $[Q_j, Q_k] = 0$, $Q = \sum_j f_j^+ f_j^- Q_j$, $[Q, Q_j] = [H^2, Q_j] = 0$, spin-$1/2$ bath reduction of $\tilde{Q}_j$, and simultaneous-eigenstate action of $Q$ and $H^2$ |
| `Papers/arxiv-2303.17837/QuadraticRelations.lean` | Section 4 | Parameters $\alpha_\pm$, monic degree-$L$ polynomials $Q(u), P(u) \in \mathbb{C}[X]$, logarithmic derivative $Q'(u)/Q(u)$, explicit Eq. (10) linear system `betheLinearSystem`, polynomial solvability `exists_nonzero_poly_betheLinearSystem`, complex root extraction `exists_roots_of_complex_poly` and `exists_bethe_roots_of_poly`, and equivalence between Eq. (9) and $S(\epsilon_j) = 0$ |
| `Papers/arxiv-2303.17837/BetheAnsatz.lean` | Section 4 | Domain-guarded boundary evaluations $S(\pm\beta)$ and continuity of $S(u)$, polynomial identity $Q(u)S(u) = f(u)P(u)$ in $\mathbb{C}[X]$, complex Bethe Ansatz equations (Eq. (11)), Lagrange interpolation sum rule (Eq. (12)), closed-form $\mathcal{Q}$ and $E^2$ (Eq. (13)), and continuous isotropic $XX$ limits $(\beta, \gamma, \lambda) \to (0, 0, 0)$ for Eqs. (11) and (13) |
| `Papers/arxiv-2303.17837/OperatorQuadratic.lean` | Section 4 | Operator quadratic identity `modifiedConservedQ_sq_of_isSpinHalfBath`, complex eigenstate corollary `quadraticEigenvalueRelation_of_modifiedConservedQ_eigenstate`, and concrete $L = 2$ joint non-vacuity witness `exists_qubit_bethe_witness` on `QubitSpace 3` |

## Fidelity Table

| Source label (file:line) | Lean declaration(s) | Hypotheses: source vs Lean | Conclusion: source vs Lean | Definitions used | Fidelity rules checked | Verdict |
|:--- |:--- |:--- |:--- |:--- |:--- |:--- |
| Section 2, Eqs. (1)–(2), spin algebra and $XY$ central spin Hamiltonian (`draft_v3.tex:104-113`) | `Papers.arxiv_2303_17837.CentralSpinSystem`, `Papers.arxiv_2303_17837.hamiltonian`, `Papers.arxiv_2303_17837.qubitCentralSpinSystem`, `Papers.arxiv_2303_17837.qubitCentralSpinSystem_isSpinHalfBath` | Source considers a central spin-$1/2$ operator $\mathbf{S}_0$ and $L$ arbitrary bath spins $\mathbf{S}_j$ satisfying $[S_j^\alpha, S_k^\beta] = i\delta_{jk}\sum_\gamma \varepsilon^{\alpha\beta\gamma} S_j^\gamma$; Lean axiomatizes this over any associative $\mathbb{C}$-algebra `A` (`[Ring A] [Algebra ℂ A]`) and instantiates it concretely on `QuantumInformation.QubitSpace (L + 1)` | Source defines $H = B^x S_0^x + B^y S_0^y + B^z S_0^z + \sum_{j=1}^L (X_j S_0^x S_j^x + Y_j S_0^y S_j^y)$; Lean `hamiltonian` matches term-for-term and `qubitCentralSpinSystem` realizes all central spin-$1/2$ and bath spin-$1/2$ axioms | `SpinAxis`, `leviCivita`, `CentralSpinSystem`, `CouplingParams`, `QuantumInformation.QubitSpace`, `QuantumInformation.pauliXOp`, `QuantumInformation.pauliYOp`, `QuantumInformation.pauliZOp` | Canonical carrier reuse from `PaperLib.LinearAlgebra.QuantumInformation.Basic`; concrete non-vacuous instantiation for all $L \in \mathbb{N}$ | `FAITHFUL` |
| Section 2 & Section 4, unitary coupling-sign symmetries, PT symmetry, and $\pm E$ spectrum pairing (`draft_v3.tex:114,309`) | `Papers.arxiv_2303_17837.centralReflection_x_conj_hamiltonian`, `Papers.arxiv_2303_17837.centralReflection_y_conj_hamiltonian`, `Papers.arxiv_2303_17837.centralReflection_z_conj_hamiltonian`, `Papers.arxiv_2303_17837.centralReflection_z_conj_hamiltonian_eq_neg`, `Papers.arxiv_2303_17837.spectrum_pairing_neg_eigenvalue`, `Papers.arxiv_2303_17837.qubitPTMap_hamiltonian`, `Papers.arxiv_2303_17837.qubit_spectrum_pairing_neg_eigenvalue` | Source uses spin-algebra sign/PT invariance for arbitrary coupling parameters $(B^x, B^y, B^z, X_j, Y_j)$; Lean takes `(sys : CentralSpinSystem L A)` and `(c : CouplingParams L)` (plus eigenstate hypothesis `hψ` for pairing), with zero extra restrictions | Source states coupling signs can be flipped by unitary/PT transformations and every $E^2$ yields both $+E$ and $-E$; Lean proves all three central-spin reflection conjugations, $U_z$-pairing between $H(\dots, B^z)$ and $H(\dots, -B^z)$, and exact same-Hamiltonian $E \leftrightarrow -E$ pairing on `QubitSpace (L + 1)` via anti-linear $\Theta$ | `centralReflection`, `hamiltonian`, `CouplingParams`, `qubitPTMap`, `qubitCentralSpinSystem` | Exact signs checked on every component; non-vanishing of $\Theta \psi$ proved from $\Theta^2 = -I$ | `FAITHFUL` |
| Section 2, Eq. (3), supercharges $\mathcal{A}^\pm$, nilpotency, chirality, and Hamiltonian decomposition (`draft_v3.tex:116-136`) | `Papers.arxiv_2303_17837.superchargePlus_sq`, `Papers.arxiv_2303_17837.superchargeMinus_sq`, `Papers.arxiv_2303_17837.S0_z_mul_superchargePlus`, `Papers.arxiv_2303_17837.S0_z_mul_superchargeMinus`, `Papers.arxiv_2303_17837.superchargePlus_add_superchargeMinus`, `Papers.arxiv_2303_17837.superchargePlus_add_superchargeMinus_eq_hamiltonian_sub`, `Papers.arxiv_2303_17837.erratum_literal_unscaled_coupling_ne`, `Papers.arxiv_2303_17837.toCouplingParams_Y_sq_add_X_sq`, `Papers.arxiv_2303_17837.toCouplingParams_Y_sq_sub_X_sq` | Source defines $\mathcal{A}^\pm = S_0^\mp((\gamma \pm i\lambda)I + \sum_j (f_j^- S_j^x \pm i f_j^+ S_j^y))$ with $f_j^\pm = \sqrt{\epsilon_j \pm \beta}$; Lean takes `(sys : CentralSpinSystem L A) (p : ModelParams L)` (plus `hp : p.WellFormed` for square-root squaring identities) | Source states $(\mathcal{A}^\pm)^2 = 0$, $S_0^z \mathcal{A}^\pm = -\mathcal{A}^\pm S_0^z$, and $\mathcal{A}^+ + \mathcal{A}^- = H - 2\mu S_0^z$; Lean proves nilpotency, chirality, the concrete 2-qubit counterexample refuting unscaled $Y_j^2 \pm X_j^2 = 2\epsilon_j, 2\beta$, and the amended identity with $X_j = 2 f_j^-, Y_j = 2 f_j^+$ | `superchargePlus`, `superchargeMinus`, `ModelParams.toCouplingParams`, `ModelParams.fPlus`, `ModelParams.fMinus` | Verified counterexample on genuine 2-qubit Hilbert space under `p.WellFormed` and documented in `## Formalization Notes` | `SOURCE_NOTE_REPAIRED (with counterexample in README.md ## Formalization Notes)` |
| Section 2, Eq. (4), supersymmetric decomposition of $H^2$, $\mathfrak{sl}(1\mid 1)$ conservation, non-negativity, and superpartner pairing (`draft_v3.tex:137-149`) | `Papers.arxiv_2303_17837.hamiltonian_sq_eq_mu_sq_add_supercharge_sum_sq`, `Papers.arxiv_2303_17837.hamiltonian_sq_eq_mu_sq_add_anticommutator`, `Papers.arxiv_2303_17837.supercharge_anticommutator_eq_operatorQ`, `Papers.arxiv_2303_17837.hamiltonian_sq_eq_operatorQ`, `Papers.arxiv_2303_17837.comm_hamiltonian_sq_sub_mu_sq_superchargePlus`, `Papers.arxiv_2303_17837.comm_hamiltonian_sq_sub_mu_sq_superchargeMinus`, `Papers.arxiv_2303_17837.superpartner_eigenstate_pairing`, `Papers.arxiv_2303_17837.inner_superchargePlus_eq_superchargeMinus_of_selfAdj`, `Papers.arxiv_2303_17837.hamiltonian_sq_sub_mu_sq_inner_nonneg`, `Papers.arxiv_2303_17837.hamiltonian_sq_sub_mu_sq_eigenvalue_nonneg`, `Papers.arxiv_2303_17837.qubit_hamiltonian_sq_sub_mu_sq_inner_nonneg`, `Papers.arxiv_2303_17837.qubit_hamiltonian_sq_sub_mu_sq_eigenvalue_nonneg` | Source uses only the central spin-$1/2$ algebra and bath spin commutation for arbitrary bath spins (and Hilbert-space inner product with Hermitian spin operators for positivity); Lean takes `(sys : CentralSpinSystem L A) (p : ModelParams L)` for the algebraic identities, arbitrary `[NormedAddCommGroup V] [InnerProductSpace ℂ V]` with self-adjointness `(hS0, hS)` for general positivity, and `QubitSpace (L + 1)` for the qubit corollary | Source proves $H^2 = \mu^2 I + (\mathcal{A}^+ + \mathcal{A}^-)^2 = \mu^2 I + \{\mathcal{A}^+, \mathcal{A}^-\} = (\gamma^2 + \lambda^2 + \mu^2)I + Q$, $\mathfrak{sl}(1\mid 1)$ conservation, non-negative spectrum of $H^2 - \mu^2 I$, and boson/fermion pairing; Lean proves all twelve theorems | `hamiltonian`, `superchargePlus`, `superchargeMinus`, `operatorQ`, `CentralSpinSystem`, `qubitCentralSpinSystem` | Arbitrary bath spins preserved for algebraic identities, superpartner pairing, and Hilbert-space spectral non-negativity via formal adjointness $\langle \mathcal{A}^+ \varphi, \psi \rangle = \langle \varphi, \mathcal{A}^- \psi \rangle$ | `FAITHFUL` |
| Section 3, scalar partial-fraction identities for $f_j^\pm$ (`draft_v3.tex:162-169`) | `Papers.arxiv_2303_17837.f_identity_first_upper`, `Papers.arxiv_2303_17837.f_identity_first_lower`, `Papers.arxiv_2303_17837.f_identity_second_upper`, `Papers.arxiv_2303_17837.f_identity_second_lower` | Source assumes distinct $\{\epsilon_j\}$ and $\epsilon_j \pm \beta > 0$ with distinct $i, j, k$; Lean takes `(hp : p.WellFormed) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)` | Source states two pairs of three-site partial-fraction identities with upper/lower sign choices; Lean proves all four identities equal to $0$ | `ModelParams.fPlus`, `ModelParams.fMinus`, `ModelParams.WellFormed` | Denominators $\epsilon_i - \epsilon_j \ne 0$ and square-root identities guarded by `hp` | `FAITHFUL` |
| Section 3, Eq. (5), generalized Gaudin operators $Q_j^\pm$ and $[Q_j^\pm, Q_k^\pm] = 0$ (`draft_v3.tex:153-173`) | `Papers.arxiv_2303_17837.gaudinPlus`, `Papers.arxiv_2303_17837.gaudinMinus`, `Papers.arxiv_2303_17837.comm_gaudinBathCore`, `Papers.arxiv_2303_17837.comm_gaudinPlus`, `Papers.arxiv_2303_17837.comm_gaudinMinus` | Source assumes distinct $\{\epsilon_j\}$ and $\epsilon_j \pm \beta > 0$ for arbitrary bath spins; Lean takes `(sys : CentralSpinSystem L A) (p : ModelParams L) (hp : p.WellFormed) (j k : Fin L)` | Source states $[Q_j^\pm, Q_k^\pm] = 0$ for all $j, k \in \{1, \dots, L\}$; Lean proves commutativity of `gaudinBathCore`, `gaudinPlus`, and `gaudinMinus` for arbitrary bath spins | `gaudinBathCore`, `gaudinPlus`, `gaudinMinus`, `CentralSpinSystem` | Full two-site and three-site commutator cancellations proved without spin-$1/2$ bath restriction | `FAITHFUL` |
| Section 3, Eqs. (6)–(7), conserved operators $Q_j$, $[Q_j, Q_k] = 0$, $Q = \sum_j f_j^+ f_j^- Q_j$, and $[H^2, Q_j] = 0$ (`draft_v3.tex:175-186`) | `Papers.arxiv_2303_17837.conservedQ_eq_conservedQExplicit`, `Papers.arxiv_2303_17837.comm_conservedQ`, `Papers.arxiv_2303_17837.operatorQ_eq_sum_conservedQ`, `Papers.arxiv_2303_17837.comm_operatorQ_conservedQ`, `Papers.arxiv_2303_17837.comm_hamiltonian_sq_conservedQ` | Source defines $Q_j = \tfrac{1}{2}(I - 2 S_0^z)Q_j^+ + \tfrac{1}{2}(I + 2 S_0^z)Q_j^-$ under well-formed parameters `p`; Lean takes `(sys : CentralSpinSystem L A) (p : ModelParams L)` (plus `(hp : p.WellFormed)` for commutativity and sum decomposition) | Source expands $Q_j$ to Eq. (7), proves $[Q_j, Q_k] = 0$, $Q = \sum_{j=1}^L f_j^+ f_j^- Q_j$, and $[Q, Q_j] = [H^2, Q_j] = 0$; Lean proves all five operator theorems | `chiralProjMinus`, `chiralProjPlus`, `conservedQ`, `conservedQExplicit`, `operatorQ`, `hamiltonian` | Verified chiral projection idempotency/orthogonality and antisymmetric sum cancellation | `FAITHFUL` |
| Section 4, Eqs. (8)–(9), modified conserved operators $\tilde{Q}_j$, spin-$1/2$ bath reduction, and operator/eigenvalue quadratic identities (`draft_v3.tex:189-206`) | `Papers.arxiv_2303_17837.comm_modifiedConservedQ`, `Papers.arxiv_2303_17837.comm_operatorQ_modifiedConservedQ`, `Papers.arxiv_2303_17837.comm_hamiltonian_sq_modifiedConservedQ`, `Papers.arxiv_2303_17837.modifiedConservedQ_eq_of_isSpinHalfBath`, `Papers.arxiv_2303_17837.modifiedConservedQ_sq_of_isSpinHalfBath`, `Papers.arxiv_2303_17837.quadraticEigenvalueRelation_of_modifiedConservedQ_eigenstate` | Source specializes to a spin-$1/2$ bath and defines $\tilde{Q}_j = Q_j - \tfrac{1}{4}(f_j^-/f_j^+ + f_j^+/f_j^-)I$; Lean takes `(hBath : sys.IsSpinHalfBath)` and `(hp : p.WellFormed)` (plus nonzero simultaneous eigenstate `ψ ≠ 0` with `q : Fin L → ℂ` for the eigenvalue corollary) | Source states commutativity, spin-$1/2$ bath cancellation, operator quadratic identities for $\tilde{Q}_j$, and complex eigenvalue quadratic relations Eq. (9); Lean proves all six theorems from first principles | `modifiedConservedQ`, `CentralSpinSystem.IsSpinHalfBath`, `QuadraticEigenvalueRelation`, `quadraticRelationRHS` | Operator quadratic identity proved directly under standard Lean axioms; `IsSpinHalfBath` inhabited on `qubitCentralSpinSystem L` | `FAITHFUL` |
| Section 4, Eq. (10), $\alpha_\pm$, $Q(u) \in \mathbb{C}[X]$, Eq. (10) linear system & complex root extraction, and rational transformation to $S(\epsilon_j) = 0$ (`draft_v3.tex:209-238`, Footnote 1) | `Papers.arxiv_2303_17837.alphaPlus_eq`, `Papers.arxiv_2303_17837.alphaMinus_eq`, `Papers.arxiv_2303_17837.alphaParam_sub_half_sq`, `Papers.arxiv_2303_17837.bethePolyQ_monic`, `Papers.arxiv_2303_17837.bethePolyQ_natDegree`, `Papers.arxiv_2303_17837.bethePolyP_monic`, `Papers.arxiv_2303_17837.bethePolyP_natDegree`, `Papers.arxiv_2303_17837.bethePolyQ_derivative_div_eval`, `Papers.arxiv_2303_17837.exists_ne_zero_ker_of_fin_succ`, `Papers.arxiv_2303_17837.exists_nonzero_poly_betheLinearSystem`, `Papers.arxiv_2303_17837.exists_roots_of_complex_poly`, `Papers.arxiv_2303_17837.exists_bethe_roots_of_poly`, `Papers.arxiv_2303_17837.mul_sq_paramEigenvalue_sub_quadraticRelationRHS`, `Papers.arxiv_2303_17837.quadraticEigenvalueRelation_paramEigenvalue_iff` | Source parameterizes $\tilde{q}_j \in \mathbb{C}$ by distinct complex roots $\{v_m\} \subset \mathbb{C}$ with $v_m \ne \epsilon_j$ under `p.WellFormed` (and extracts roots of $Q(u)$ from the $L \times (L+1)$ linear system for Eq. (10)); algebraic/degree identities (`alpha*`, `bethePoly{P,Q}_*`, `exists_ne_zero_ker_of_fin_succ`, `exists_nonzero_poly_betheLinearSystem`, `exists_roots_of_complex_poly`) need no extra guards; `bethePolyQ_derivative_div_eval` takes `(hu : ∀ j, u ≠ v j)`; `exists_bethe_roots_of_poly` takes `(hp : p.WellFormed)`, `hdeg`, `hne`, `hsys`; `mul_sq_paramEigenvalue_sub_quadraticRelationRHS` & `quadraticEigenvalueRelation_paramEigenvalue_iff` take `(hp : p.WellFormed) (hv : Function.Injective v) (hεv : ∀ j m, (p.ε j : ℂ) ≠ v m)` | Source defines $\alpha_\pm = \tfrac{1}{2}(L + 1 \pm 1)$, $Q(u) = \prod_j (u - v_j)$, proves $Q'(u)/Q(u) = \sum_j (u - v_j)^{-1}$, non-trivial solution of the Eq. (10) linear system and complex root extraction (with degree-drop factorization for Footnote 1), and transforms Eq. (9) into $S(\epsilon_j) = 0$; Lean proves all fourteen results over $\mathbb{C}$ | `QuadraticEigenvalueRelation`, `alphaPlus`, `alphaMinus`, `alphaParam`, `paramEigenvalue`, `bethePolyQ`, `bethePolyP`, `betheParamTarget`, `betheLinearSystem`, `betheRatS` | Full complex Bethe roots (`Fin L → ℂ`), algebraic closure via `Complex.isAlgClosed`, and all denominators explicitly guarded | `FAITHFUL` |
| Section 4, boundary evaluations $S(\pm\beta)$ and continuity of $S(u)$ (`draft_v3.tex:239-243`) | `Papers.arxiv_2303_17837.natDegree_bethePolyQS_le`, `Papers.arxiv_2303_17837.eval_bethePolyQS_eq_mul_betheRatS`, `Papers.arxiv_2303_17837.eval_bethePolyQS_beta`, `Papers.arxiv_2303_17837.eval_bethePolyQS_neg_beta`, `Papers.arxiv_2303_17837.continuousAt_betheRatS`, `Papers.arxiv_2303_17837.betheRatS_eval_beta`, `Papers.arxiv_2303_17837.betheRatS_eval_neg_beta`, `Papers.arxiv_2303_17837.tendsto_betheRatS_beta`, `Papers.arxiv_2303_17837.tendsto_betheRatS_neg_beta` | Source evaluates $S(\pm\beta)$ on the rational-function domain; Lean takes `(hv : Function.Injective v)` and `(hεv : ∀ j m, (p.ε j : ℂ) ≠ v m)` together with `(hβv : ∀ m, v m ≠ (p.β : ℂ))` for `betheRatS_eval_beta` / `tendsto_betheRatS_beta`, `(hβv : ∀ m, v m ≠ -(p.β : ℂ))` for `betheRatS_eval_neg_beta` / `tendsto_betheRatS_neg_beta`, and `(hu : ∀ m, u ≠ v m)` for `continuousAt_betheRatS` (`eval_bethePolyQS_eq_mul_betheRatS` takes `hu`; polynomial degree/eval identities `natDegree_bethePolyQS_le`, `eval_bethePolyQS_[neg_]beta` need no denominator guards) | Source states $\deg(QS) \le L+1$, $S(\beta) = \alpha_\pm^2 \beta^2 - 2\lambda^2 \beta$, and $S(-\beta) = \alpha_\pm^2 \beta^2 + 2\gamma^2 \beta$; Lean proves all nine polynomial, continuity, limit, and boundary-evaluation theorems over $\mathbb{C}$ | `betheRatS`, `bethePolyQS`, `bethePolyQ` | All denominators `v m - v n`, `(p.ε j : ℂ) - v m`, and `u - v m` guarded against `div_zero` artifacts via continuity at $u = \pm\beta$ | `FAITHFUL` |
| Section 4, Eq. (11), factorization $S(u) = f(u)P(u)/Q(u)$ and complex Bethe Ansatz equations (`draft_v3.tex:244-275`) | `Papers.arxiv_2303_17837.eval_bethePolyP_beta_ne_zero`, `Papers.arxiv_2303_17837.eval_bethePolyP_neg_beta_ne_zero`, `Papers.arxiv_2303_17837.bethePolyQS_eq_betheLinearF_mul_bethePolyP`, `Papers.arxiv_2303_17837.betheRatS_eq_betheLinearF_mul_div`, `Papers.arxiv_2303_17837.mul_betheLinearF_mul_div_eq`, `Papers.arxiv_2303_17837.mul_betheRatS_eq_div_prod_erase`, `Papers.arxiv_2303_17837.betheLinearF_mul_bethePolyP_div_prod_erase_eq`, `Papers.arxiv_2303_17837.betheResidueCoeff_eq_betheEquationRHS`, `Papers.arxiv_2303_17837.eval_bethePolyQS_div_prod_erase_eq`, `Papers.arxiv_2303_17837.betheAnsatzEquation_of_bethePolyQS_eq` | Lean takes `(hp : p.WellFormed)` on all theorems needing $P(\pm\beta) \ne 0$ or $\epsilon_j \ne \epsilon_k$; `bethePolyQS_eq_betheLinearF_mul_bethePolyP` takes `hp`, `(hβ : p.β ≠ 0)`, `hzeros`; `betheRatS_eq_betheLinearF_mul_div` takes `hp`, `hβ`, `(hv : Function.Injective v)`, `(hεv : ∀ j m, (p.ε j : ℂ) ≠ v m)`, `hS`, `(hu : ∀ m, u ≠ v m)`; `mul_betheLinearF_mul_div_eq` takes `hp`, `hu`; `mul_betheRatS_eq_div_prod_erase` takes `hu`; `betheLinearF_mul_bethePolyP_div_prod_erase_eq` takes `hp`, `hv`, `(hβ1 : v l ≠ (p.β : ℂ))`, `(hβ2 : v l ≠ -(p.β : ℂ))`; `betheResidueCoeff_eq_betheEquationRHS` takes `(hεv : ∀ j, (p.ε j : ℂ) ≠ v l)`; `eval_bethePolyQS_div_prod_erase_eq` takes `hv`, `hεv`; `betheAnsatzEquation_of_bethePolyQS_eq` takes `hp`, `hQS`, `hv`, `(hβ : ∀ l, v l ≠ (p.β : ℂ) ∧ v l ≠ -(p.β : ℂ))`, `(hεv : ∀ j l, (p.ε j : ℂ) ≠ v l)` | Source proves $Q(u)S(u) = f(u)P(u)$ with $f(u) = \tfrac{1}{2}((\alpha_\pm^2 \beta - 2\lambda^2)\tfrac{Q(\beta)}{P(\beta)}(u+\beta) - (\alpha_\pm^2 \beta + 2\gamma^2)\tfrac{Q(-\beta)}{P(-\beta)}(u-\beta))$, $S(u) = f(u)P(u)/Q(u)$, and residue Bethe Ansatz equations Eq. (11); Lean proves all ten theorems over $\mathbb{C}[X]$ and $\mathbb{C}$ | `betheRatS`, `bethePolyQS`, `betheLinearF`, `bethePolyP`, `betheResidueCoeff`, `BetheAnsatzEquation` | Polynomial root-counting uniqueness in `ℂ[X]` and residue extraction at $u = v_l$ verified with every denominator (`P(±β)`, `v l - v n`, `ε j - v l`, `v l ± β`) guarded | `FAITHFUL` |
| Section 4, Eqs. (12)–(13), Lagrange interpolation sum rule, closed-form $\mathcal{Q}$ and $E^2$, and joint non-vacuity (`draft_v3.tex:277-309`) | `Papers.arxiv_2303_17837.eval_bethePolyP_sub_bethePolyQ_eq_lagrange`, `Papers.arxiv_2303_17837.summedBetheEquation_of_betheAnsatzEquation`, `Papers.arxiv_2303_17837.eigenvalueQ_paramEigenvalue_eq`, `Papers.arxiv_2303_17837.energySq_eq_energySqFormula`, `Papers.arxiv_2303_17837.operatorQ_mul_of_modifiedConservedQ_eigenstate`, `Papers.arxiv_2303_17837.hamiltonian_sq_mul_of_modifiedConservedQ_eigenstate`, `Papers.arxiv_2303_17837.exists_qubit_bethe_witness` | `eval_bethePolyP_sub_bethePolyQ_eq_lagrange` takes `(hv : Function.Injective v)`; `summedBetheEquation_of_betheAnsatzEquation` takes `(hp : p.WellFormed)`, `hv`, `(hβ : ∀ l, v l ≠ (p.β : ℂ) ∧ v l ≠ -(p.β : ℂ))`, `(hεv : ∀ j l, (p.ε j : ℂ) ≠ v l)`, `(hbae : BetheAnsatzEquation p α v)`; `eigenvalueQ_paramEigenvalue_eq` takes `hp`, `(hεv : ∀ j m, (p.ε j : ℂ) ≠ v m)`; `energySq_eq_energySqFormula` takes `hp`, `hεv`, `(hsum : SummedBetheEquation p α v)`; `operatorQ_mul_*` and `hamiltonian_sq_mul_*` take `hp` and `hψ`; `exists_qubit_bethe_witness` is unconditional | Source derives Lagrange expansion of $P(u) - Q(u)$, Eq. (12), closed-form $\mathcal{Q}$, and Eq. (13) for $E^2$; Lean proves all six general theorems over $\mathbb{C}$ plus `exists_qubit_bethe_witness` jointly inhabiting all hypotheses on `QubitSpace 3` ($L = 2$) | `SummedBetheEquation`, `eigenvalueQ`, `eigenvalueQParam`, `energySqFormula`, `qubitCentralSpinSystem` | Joint satisfiability of `WellFormed`, `IsSpinHalfBath`, non-empty off-diagonal sums, complex-conjugate roots $v = (4 + 2i, 4 - 2i)$, `QuadraticEigenvalueRelation`, `BetheAnsatzEquation`, `SummedBetheEquation`, and `energySqFormula = 359 / 8` proved on a non-degenerate $L = 2$ anisotropic witness | `FAITHFUL` |
| Section 4, continuous isotropic $XX$ limit $(\beta, \gamma, \lambda) \to (0, 0, 0)$ for Eqs. (11) and (13) (`draft_v3.tex:313`) | `Papers.arxiv_2303_17837.tendsto_energySqFormula_xx_limit`, `Papers.arxiv_2303_17837.tendsto_energySqFormula_xx_limit_dark`, `Papers.arxiv_2303_17837.tendsto_energySqFormula_xx_limit_bright`, `Papers.arxiv_2303_17837.energySqFormula_xx_limit_dark`, `Papers.arxiv_2303_17837.energySqFormula_xx_limit_bright`, `Papers.arxiv_2303_17837.tendsto_betheEquationLHS_xx_limit`, `Papers.arxiv_2303_17837.tendsto_betheEquationRHS_xx_limit`, `Papers.arxiv_2303_17837.betheAnsatzEquation_xx_limit_iff`, `Papers.arxiv_2303_17837.betheAnsatzEquation_xx_limit_dark_iff`, `Papers.arxiv_2303_17837.betheAnsatzEquation_xx_limit_bright_iff` | `tendsto_energySqFormula_xx_limit*` take `(hε : ∀ j, ε j ≠ 0)` guarding $P(0) \ne 0$; `tendsto_betheEquationLHS_xx_limit` takes `hε`, `(hv : Function.Injective v)`, `(hl0 : v l ≠ 0)`; `tendsto_betheEquationRHS_xx_limit` takes `hv`, `(hεv : ∀ j, (ε j : ℂ) ≠ v l)`; `energySqFormula_xx_limit_{dark,bright}` take `(hp : p.WellFormed)` and `p.β = 0, p.γ = 0, p.«λ» = 0`; `betheAnsatzEquation_xx_limit*_iff` take `hp`, `hv`, `(hεv : ∀ j l, (p.ε j : ℂ) ≠ v l)`, `(hv0 : ∀ l, v l ≠ 0)`, and `p.β = 0, p.γ = 0, p.«λ» = 0` | Source remarks that in the limit $\beta, \gamma, \lambda \to 0$, Eqs. (11) and (13) reduce to the $XX$ model Bethe Ansatz equations and dark/bright energies; Lean proves `Filter.Tendsto` limits at $(0, 0, 0)$ and exact characterizations for both Eq. (11) ($\sum_j \frac{\epsilon_j}{\epsilon_j - v_l} + 2\sum_{m \ne l} \frac{v_m}{v_l - v_m} = 0$ or $2$) and Eq. (13) ($E^2 = \mu^2$ or $\mu^2 - 2\sum_l v_l + \sum_j \epsilon_j$) | `energySqFormula`, `betheEquationLHS`, `betheEquationRHS`, `BetheAnsatzEquation`, `alphaMinus`, `alphaPlus` | Denominators $P(0) \ne 0$, $v_l \ne 0$, $v_l - v_m \ne 0$, and $\epsilon_j - v_l \ne 0$ explicitly guarded; no `div_zero` limit collapse | `FAITHFUL` |
