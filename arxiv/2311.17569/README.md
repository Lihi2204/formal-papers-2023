# Characterizing the Ambiguity in Topological Entanglement Entropy (`arXiv:2311.17569v1`)

Lean 4 formalization of Yingcheng Li, *"Characterizing the ambiguity in topological entanglement
entropy"*, `arXiv:2311.17569v1`, verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record statement discrepancies observed in the compiled LaTeX source
`draft006.tex` of Yingcheng Li, *"Characterizing the ambiguity in
topological entanglement entropy"*, `arXiv:2311.17569v1`, together with the corresponding
machine-checked counterexamples and amended statements in `namespace Papers.arxiv_2311_17569`.

### 1. Section 2 (`draft006.tex`, line 285): Omitted Restriction Factor $W_{\gamma, c}$

- **Compiled statement**: In Section 2 (Eq. (2.2), line 285), compatibility between bulk
  anyon fusion and bulk-to-boundary decomposition $\alpha = \bigoplus_{a \in \mathcal{D}}
  W_{\alpha, a}\, a$ is written as
  $$\sum_{\gamma} N^{\gamma}_{\alpha\beta} = \sum_{a, b} N^c_{ab}\, W_{\alpha, a}\, W_{\beta, b},$$
  where the right-hand side depends on the boundary anyon $c \in \mathcal{D}$ while the left-hand
  side omits the restriction multiplicity $W_{\gamma, c}$.
- **Counterexample**: In `Papers.arxiv_2311_17569.erratum_sec2_line285_missing_W_factor`
  (`ErrataWitnesses.lean`), taking the `D(ℤ₂)` toric code bulk `toricCodeBulk` and smooth gapped
  boundary `tcSmoothGBC` ($A = \{1, m\}$) with $\alpha = \beta = 1$ (`tcOne`) and the nontrivial
  boundary anyon $c = 1 \in \mathbb{Z}_2$ gives $\sum_\gamma N^\gamma_{1, 1} = 1 \neq 0 =
  \sum_{a, b} N^1_{ab}\, W_{1, a}\, W_{1, b}$.
- **Formalized statement**: `GappedBoundaryCond.W_fusion` (`Defs.lean`) states the fusion-ring
  homomorphism identity
  $$\sum_{\gamma} N^{\gamma}_{\alpha\beta}\, W_{\gamma, c} =
    \sum_{a, b} N^c_{ab}\, W_{\alpha, a}\, W_{\beta, b},$$
  verified on both `tcSmoothGBC` and `tcRoughGBC`.

### 2. Section 3.2 (`draft006.tex`, line 435, Eq. (3.19)): Sign of the Classical Mixing Term

- **Compiled statement**: For a normalized torus ground-state superposition
  $\lvert\psi\rangle = \sum_\alpha \psi_\alpha \lvert\psi_\alpha\rangle$, Eq. (3.19) (line 435)
  writes
  $$S_{\mathrm{TEE}} = -2 \sum_\alpha \lvert\psi_\alpha\rvert^2 \ln\frac{D}{d_\alpha}
    + \sum_\alpha \lvert\psi_\alpha\rvert^2 \ln\lvert\psi_\alpha\rvert^2,$$
  whereas the surrounding paragraph notes that this classical superposition entropy enhances the
  mixture of the reduced state $\rho = \bigoplus_\alpha \lvert\psi_\alpha\rvert^2 \rho_\alpha$.
  Because $\ln\lvert\psi_\alpha\rvert^2 \le 0$ for $\lvert\psi_\alpha\rvert^2 \in (0, 1)$, the von
  Neumann entropy $-\mathrm{Tr}(\rho \ln \rho)$ carries a minus sign in front of
  $\sum_\alpha \lvert\psi_\alpha\rvert^2 \ln\lvert\psi_\alpha\rvert^2$.
- **Counterexample**: `Papers.arxiv_2311_17569.erratum_sec32_line435_superposition_sign`
  (`ErrataWitnesses.lean`) evaluates `torusSuperpositionDensityMatrix tcSmoothGBC 2 2
  tcUniformTorusAmp` at uniform amplitudes $\psi_\alpha = 1/2$ across the four anyons of
  $D(\mathbb{Z}_2)$: subtracting the area-law term $4 \ln 2$ gives $0$ ($-2 \ln 2 + 2 \ln 2$),
  whereas the expression with $+ \sum_\alpha \lvert\psi_\alpha\rvert^2 \ln\lvert\psi_\alpha\rvert^2$
  evaluates to $-4 \ln 2$.
- **Formalized statement**: `torusSuperpositionDensityMatrix_vonNeumannEntropy` (`ClosedEB.lean`) and
  `cylinderSuperpositionDensityMatrix_vonNeumannEntropy` (`OpenEB.lean`) prove the exact von Neumann
  entropy with $-\sum_\alpha \lvert\psi_\alpha\rvert^2 \ln(\lvert\psi_\alpha\rvert^2)$ (equivalently
  $+\sum_\alpha \mathrm{negMulLog}(\lvert\psi_\alpha\rvert^2) \ge 0$).

### 3. Section 5.3.1 (`draft006.tex`, line 671): Swapped Eigenvector Coefficients

- **Compiled statement**: Following diagonalization of each $2 \times 2$ closed-EB block
  $\begin{pmatrix} p & \sqrt{p(1-p)}\,e^{i\phi} \\ \sqrt{p(1-p)}\,e^{-i\phi} & 1-p \end{pmatrix}$,
  line 671 writes the eigenvectors as
  $\lvert\phi^{\pm}, \{x_i\}\rangle = \sqrt{1-p}\,\lvert\{x_i\}\rangle^e \pm
  \sqrt{p}\,e^{i\phi/2}\lvert\{x_i\}\rangle^m$, stating that the plus vector has eigenvalue $1$
  (before dividing by $\Psi = 2^{n-1}$).
- **Counterexample**: `Papers.arxiv_2311_17569.erratum_sec531_line671_swapped_eigenvector`
  (`ErrataWitnesses.lean`) evaluates `closedEMBlock 1 1 0` ($n = 1, p = 1, \phi = 0$), which equals
  $\begin{pmatrix} 1 & 0 \\ 0 & 0 \end{pmatrix}$, on the vector
  $(\sqrt{1-1}, \sqrt{1})^T = (0, 1)^T$, obtaining $(0, 0)^T \neq (0, 1)^T$.
- **Formalized statement**: `closedEMUnitary` and `closedEMBlock_eq_conj_diagonal`
  (`ElectricMagneticDuality.lean`) establish the spectral factorization using the orthonormal
  eigenvectors $(\sqrt{p},\, \sqrt{1-p}\,e^{-i\phi})^T$ (eigenvalue $2^{-(n-1)}$) and
  $(\sqrt{1-p},\, -\sqrt{p}\,e^{-i\phi})^T$ (eigenvalue $0$).

### 4. Section 5.3.2 (`draft006.tex`, line 691): Coherence Entries $c$ and $f$ in the $3 \times 3$ Open-EB Block

- **Compiled statement**: For the $3 \times 3$ open-EB block
  $$\begin{pmatrix} p & c & d \\ c^* & p & f \\ d^* & f^* & 2 - 2p \end{pmatrix}$$
  in Eq. (5.11) (lines 683–688), line 691 specifies
  $$p = \frac{1}{2}, \qquad c = e^{i\phi}, \qquad d = \frac{\lambda e^{i\phi'}}{\sqrt{2}}, \qquad
    f = \frac{\lambda e^{i\phi - i\phi'}}{\sqrt{2}},$$
  and lines 693–695 state that the eigenvalues are $\frac{1 \pm \lambda}{2}$ and $0$ (before
  dividing by $\Psi = 2^{n+1}$) with eigenvectors
  $\frac{1}{2}(\lvert e_1\rangle + e^{i\phi}\lvert e_2\rangle \pm 2^{1/4} e^{i\phi'}\lvert m\rangle)$.
  Two typographical slips occur in line 691:
  1. Setting $\lvert c \rvert = 1 > p = 1/2$ makes the upper-left $2 \times 2$ principal minor
     $p^2 - \lvert c \rvert^2 = -3/4 < 0$, so the block is never positive semidefinite; rank
     reduction of the $\begin{pmatrix} 1/2 & c \\ c^* & 1/2 \end{pmatrix}$ subblock requires
     $c = \frac{1}{2} e^{i\phi}$.
  2. For the column vector with second component $e^{-i\phi}$ and third component
     $\propto e^{-i\phi'}$ to match the Hermitian outer product, entry $(1, 2)$ is
     $f = \frac{\lambda}{\sqrt{2}} e^{-i(\phi - \phi')}$ rather than $e^{+i(\phi - \phi')}$.
- **Counterexamples**:
  - `Papers.arxiv_2311_17569.erratum_sec532_line691_c_norm_not_posSemidef`
    (`ErrataWitnesses.lean`) shows `¬ (literalOpenEMCore 0 0 0).PosSemidef`.
  - `Papers.arxiv_2311_17569.erratum_sec532_line691_f_phase_not_posSemidef`
    (`ErrataWitnesses.lean`) shows that even after repairing $c = \frac{1}{2} e^{i\phi}$, retaining
    $f = \frac{\lambda}{\sqrt{2}} e^{+i(\phi - \phi')}$ at $\lambda = 1, \phi = \pi/2, \phi' = 0$
    yields determinant $-1 \neq 0$ (no zero eigenvalue) and fails positive semidefiniteness.
- **Formalized statement**: `openEMBlock`, `openEMBlock_eq_conj_diagonal`,
  `openEMDensityMatrix_isDensityMatrix`, and `openEMDensityMatrix_vonNeumannEntropy`
  (`ElectricMagneticDuality.lean`) use $c = \frac{1}{2} e^{i\phi}$ and
  $f = \frac{\lambda}{\sqrt{2}} e^{-i(\phi - \phi')}$, recovering the exact eigenvalues
  $\frac{1 \pm \lambda}{2^{n+1}}$ and $0$ and the entropy formula of line 697 for all $\phi, \phi'$.

### 5. Appendix C (`draft006.tex`, line 804): Single-Site ($n = 1$) Non-Abelian Boundary Case

- **Compiled statement**: The second bullet of Appendix C (line 804) states
  $$\sum_{\prod x_i = a} \frac{d_{x_1}\cdots d_{x_n}}{d_a D^{n-1}}
    \ln \frac{d_{x_1}\cdots d_{x_n}}{d_a D^{n-1}}
    = n \sum_{x \in \mathcal{D}} \frac{d_x^2}{D} \ln \frac{d_x}{D} + \ln \frac{D}{d_a}$$
  without restricting $n \ge 2$. In the derivation (lines 809–810), the step peeling $x_n$ uses the
  $(n - 1)$-anyon partition identity $\sum_{\prod_{i=1}^{n-1} x_i = c} d_{x_1}\cdots d_{x_{n-1}} =
  d_c D^{n-2}$, which requires $n - 1 \ge 1$ (i.e. $n \ge 2$) whenever $d_a \neq 1$. (When
  $a = 1$, $d_1 = 1$ makes both sides $0$ at $n = 1$, and when all $d_x = 1$ both sides also agree
  at $n = 1$.)
- **Counterexample**: `Papers.arxiv_2311_17569.erratum_appC_line804_n1_nonpointed`
  (`ErrataWitnesses.lean`) instantiates `fibonacciBoundaryRing` ($d_1 = 1$,
  $d_\tau = \frac{1 + \sqrt{5}}{2}$) at $n = 1$ and $a = \tau$: the left-hand side is $0$ (single
  channel of probability $1$), while the right-hand side equals $-\frac{1}{D}\ln d_\tau < 0$.
- **Formalized statement**: `BoundaryFusionRing.sum_negMulLog_channelProb` (`ClosedEB.lean`) proves
  the negated entropy identity under `2 ≤ n` for general fusion rings (and
  `openSegmentDensityMatrix_vonNeumannEntropy` in `OpenEB.lean` holds for all `1 ≤ n` because an
  open segment has $n$ interior sites plus two endpoint junctions).

### 6. Appendix D (`draft006.tex`, line 826): Relative Phase Sign in the Two-Site Coherent State

- **Compiled statement**: Line 826 writes the two-site coherent sphere decomposition as
  $$\lvert\psi\rangle = \frac{1}{\sqrt{\Psi}} \sum_{\prod x_i = 1} \Bigl[
    \sqrt{\lambda}\,(\lvert x_{pq}\rangle + e^{i\phi/2}\lvert\tilde{x}_{pq}\rangle)_A
      (\lvert\tilde{x}_{pq}\rangle + e^{i\phi/2}\lvert x_{pq}\rangle)_B
    + \sqrt{1-\lambda}\,(\lvert x_{pq}\rangle - e^{i\phi/2}\lvert\tilde{x}_{pq}\rangle)_A
      (\lvert\tilde{x}_{pq}\rangle - e^{i\phi/2}\lvert x_{pq}\rangle)_B \Bigr],$$
  followed in line 832 by the reduced density matrix block
  $\begin{pmatrix} 1 & \lambda e^{i\phi} \\ \lambda e^{-i\phi} & 1 \end{pmatrix}$. Writing
  $+e^{i\phi/2}$ on both subsystems $A$ and $B$ causes the phases to cancel in the inner product of
  the $B$-factors rather than add, leaving an off-diagonal entry proportional to $(2\lambda - 1)
  \cos(\phi/2)$ that does not vanish at $\lambda = 0$.
- **Counterexample**: `Papers.arxiv_2311_17569.erratum_appD_line826_same_sign_phase_offdiag`
  (`ErrataWitnesses.lean`) computes the partial trace $M M^\dagger$ of the literal two-site
  coefficient matrix at $\lambda = 0, \phi = 0$, obtaining off-diagonal entry $-2 \neq 0$.
- **Formalized statement**: `inhomogeneousBlock`, `inhomogeneousSphereDensityMatrix_isDensityMatrix`,
  and `inhomogeneousSphereDensityMatrix_vonNeumannEntropy` (`OperatorConstraint.lean`) formalize
  the Hermitian block-diagonal reduced density matrix of line 832 (corresponding to opposite phase
  signs $e^{-i\phi/2}$ on subsystem $B$) and verify the entropy formula of line 839.

## Source & Attribution

- **Title**: Characterizing the ambiguity in topological entanglement entropy
- **Author**: Yingcheng Li
- **Copyright**: Copyright © 2023 Yingcheng Li (retained under the Creative Commons license below)
- **Source**: https://arxiv.org/abs/2311.17569 (`arXiv:2311.17569v1`, submitted 2023-11-29, updated
  2023-12-01)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) —
  https://creativecommons.org/licenses/by/4.0/ (full legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Pursuant to Section 5 of CC BY 4.0, the original work is provided
  "as-is" and "as-available", without representations or warranties of any kind (see
  https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2311_17569/`,
  `Papers/arxiv_2311_17569.lean`, and `README.md` constitute an AI-generated Lean 4
  formalization adapted from the preprint `arXiv:2311.17569v1`, translating its mathematical
  definitions, derivations, and examples into machine-checked Lean 4 code. No endorsement by, or
  affiliation with, the original author or copyright holder is implied.

## Mathematical Scope

Every mathematical definition, partition-function normalization, reduced density matrix
construction, von Neumann entropy identity, operator-constraint derivation, and concrete
$D(\mathbb{Z}_2)$ toric code calculation in `draft006.tex`
(`arXiv:2311.17569v1`) is formalized under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with zero custom axioms, zero megatheorems, and zero unproved conjecture
hypotheses:

- **Bulk and boundary fusion calculus (Section 2, Appendices A–C)**: Bulk topological orders are
  represented on canonical `CategoryTheory.ModularFusionRing` carriers (instantiated for the
  $D(\mathbb{Z}_2)$ toric code via `ModularFusionRing.kitaevQuantumDouble 2` on
  `ZMod 2 × ZMod 2`), coupled to boundary anyon fusion rings (`BoundaryFusionRing`), bulk-to-boundary
  condensation/restriction matrices (`GappedBoundaryCond`), and open-segment junction calculi
  (`OpenSegmentJunction`).
- **Closed entanglement boundaries on the sphere and torus (Section 3.1–3.2, Appendix C)**:
  Exact multi-anyon partition functions $\sum_{\prod x_i = a} d_{x_1}\cdots d_{x_n} = d_a D^{n-1}$,
  quantum density matrix proofs (`Matrix.IsDensityMatrix`), and von Neumann entropy formulas
  (`Matrix.vonNeumannEntropy`) for the sphere ground state (including invariance of $-\ln D$ across
  all gapped boundary conditions and comparison with the unconstrained area-law state) and for pure
  topological sectors and coherent ground-state superpositions on a torus cylinder.
- **Subsystem half-loop operators and inhomogeneity (Section 3.3–3.4, Section 4.1, Appendix D)**:
  Defect-flipping half-loop operators `halfLoopOp` on $\mathbb{Z}_2$ boundary configurations,
  injectivity of irrational circle rotations (`irrationalCircleStep_orbit_injective`), the
  closed-circle generator constraint $\prod_{i} O_1^{x_i, x_i + \theta} = 1$ halving the allowed
  configurations to $2^{n-1}$, the open-segment generator product
  $\prod_i O^{x_i, x_{i+1}} = O^{z_1, z_2}$, and the inhomogeneous two-site coherence subleading
  entropy $-\frac{1+\lambda}{2}\ln\frac{1+\lambda}{2} - \frac{1-\lambda}{2}\ln\frac{1-\lambda}{2}$.
- **Open entanglement boundaries on the disk and cylinder (Section 4.1–4.2)**: General open-segment
  partition functions and von Neumann entropies, the $2 \times 2$ table of $D(\mathbb{Z}_2)$ disk
  topological entanglement entropies ($S_{\mathrm{TEE}} = 0$ for $A = B$ on `tcSameJunction`, and
  $S_{\mathrm{TEE}} = -\ln 2$ for $A \neq B$ on `tcMixedJunction`), and cylinder sector and
  superposition entropies.
- **Electric-magnetic duality and $K$-matrix folding compatibility (Section 5)**: Composite
  subsystem density matrices on $\mathcal{H}^{\mathrm{EM}} = \mathcal{H}^e \oplus \mathcal{H}^m$,
  exact entropies of the incoherent mixture $\rho^p$, the $(p, \phi)$-independent entropy
  $(n - 1)\ln 2$ of the coherent closed-EB state, the $3 \times 3$ block spectral decomposition and
  exact entropy $(n + 1)\ln 2 - \frac{1+\lambda}{2}\ln(1+\lambda) -
  \frac{1-\lambda}{2}\ln(1-\lambda)$ of the coherent open-EB state, and existence and uniqueness of
  the junction coherence parameter $\lambda_* \in [0, 1]$ (and $-\lambda_* \in [-1, 0]$) matching
  the $K$-matrix folding-trick value $S_{\mathrm{TEE}}(\pm\lambda_*) = -\frac{1}{2}\ln 2$.

Statement discrepancies in `arXiv:2311.17569v1` and their machine-checked counterexamples are
documented in `## Formalization Notes` and `Papers/arxiv_2311_17569/ErrataWitnesses.lean`.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2311_17569/Defs.lean` | `BoundaryFusionRing`, `GappedBoundaryCond`, `OpenSegmentJunction`, and concrete $D(\mathbb{Z}_2)$ models (`toricCodeBulk`, `tcSmoothGBC`, `tcRoughGBC`, `tcSameJunction`, `tcMixedJunction`) (Section 2, Appendices A–C) |
| `Papers/arxiv_2311_17569/ClosedEB.lean` | Appendix C partition/entropy sum rules, sphere ground-state entropy and GBC independence (Section 3.1), and torus cylinder sector and superposition entropies (Section 3.2) |
| `Papers/arxiv_2311_17569/OpenEB.lean` | Open-segment reduced density matrices and entropies, $D(\mathbb{Z}_2)$ disk TEE table (Section 4.1), and cylinder open-EB sector and superposition entropies (Section 4.2) |
| `Papers/arxiv_2311_17569/OperatorConstraint.lean` | Subsystem half-loop algebra, irrational-shift orbits, closed-circle and open-segment operator constraints, and inhomogeneous sphere coherence entropy (Sections 3.3–3.4, 4.1, Appendix D) |
| `Papers/arxiv_2311_17569/ElectricMagneticDuality.lean` | Incoherent and EM-coherent block-diagonal density matrices on $\mathcal{H}^e \oplus \mathcal{H}^m$ and unique $K$-matrix coherence parameter $\pm\lambda_*$ (Section 5) |
| `Papers/arxiv_2311_17569/ErrataWitnesses.lean` | Formal counterexamples on genuine carriers for the discrepancies recorded in `## Formalization Notes` |
| `Papers/arxiv_2311_17569.lean` | Root umbrella re-exporting all modules under `namespace Papers.arxiv_2311_17569` |

Upstream block-diagonal and $2 \times 2$ Hermitian von Neumann entropy infrastructure added for
this formalization lives in `PaperLib/InformationTheory/QuantumEntropy/BlockDiagonal.lean`.
