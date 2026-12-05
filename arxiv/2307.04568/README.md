# Global Synchronization on Time-Varying Higher-Order Structures (`arXiv:2307.04568v1`)

Lean 4 formalization of the mathematical framework, Master Stability Equation reductions,
coupled oscillator linearizations, and time-varying hypergraph constructions in
Md Sayeed Anwar, Dibakar Ghosh, and Timoteo Carletti, *Global synchronization on time-varying
higher-order structures* (`arXiv:2307.04568v1`).

## Formalization Notes

The notes below record mathematical discrepancies identified in the compiled LaTeX source
(`CarlettiEtAl.tex`, `arXiv:2307.04568v1`) during formalization
in Lean 4, together with the amended formulations and compiling counterexamples proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Sign of the Laplacian Term in General Non-Invasive Linearization (Appendix A, Eq. (A5))

- **Source location**: `CarlettiEtAl.tex`, Appendix A (`app:noninv`), Eq. (A5) (`eq:linearizedpent`, line 435).
- **Note**: In Section II, Eq. (7) (`eq:Lij`, lines 103–105), the higher-order
  Laplacian is defined with negative diagonal entries and positive off-diagonal entries:
  $$L^{(d)}_{ij}(t) = \begin{cases} -d!\,k_i^{(d)}(t) & \text{if } i = j, \\ (d-1)!\,k_{ij}^{(d)}(t) & \text{if } i \neq j. \end{cases}$$
  Substituting Eq. (7) into Eq. (A4) (`eq:linearizedquat`, line 430), where each term is
  $(d-1)!\,k^{(d)}_{ij_\ell}(t)\,\frac{\partial \vec{g}^{(d)}}{\partial \vec{x}_{j_\ell}}\big\rvert_{(\vec{s},\dots,\vec{s})}(\delta\vec{x}_{j_\ell}-\delta\vec{x}_i)$,
  produces a **plus** sign in front of $\sum_{d=1}^D q_d \sum_{j=1}^n L^{(d)}_{ij}(t) [\dots] \delta\vec{x}_j$,
  matching Eq. (8) (`eq:linearized2`, line 114). Printed Eq. (A5) instead writes a minus sign:
  $$\delta\dot{\vec{x}}_i = \mathbf{J}_f\delta\vec{x}_i - \sum_{d=1}^D q_d\sum_{j=1}^n L^{(d)}_{ij}(t)\left[\frac{\partial\vec{g}^{(d)}}{\partial\vec{x}_{j_1}}+\dots+\frac{\partial\vec{g}^{(d)}}{\partial\vec{x}_{j_d}}\right]_{(\vec{s},\dots,\vec{s})}\delta\vec{x}_j.$$
- **Lean formalization and counterexample**:
  - Repaired Fréchet derivative: `nonInvasive_hasFDerivAt` in `Papers/arxiv-2307.04568/HigherOrderLaplacian.lean`.
  - Compiling counterexample on the complete graph $K_2$ (`n = 2`, `D = 1`, `q₁ = 1`): `erratum_eq_A5_sign_counterexample` in `Papers/arxiv-2307.04568/StuartLandau.lean` (evaluates the true coupling derivative at node `0` on $\delta x = (1, 0)$ to `-1`, whereas printed Eq. (A5) yields `+1`).

### 2. Sign of the Effective Laplacian Term in Additive-Difference Coupling (Appendix A, Eqs. (A7) & (A9))

- **Source location**: `CarlettiEtAl.tex`, Appendix A (`app:noninv`), Eq. (A7) (`eq:linearizedpent2`, line 450) and Eq. (A9) (`eq:GLHGlinalpha3_app`, line 462).
- **Note**: For $g^{(d)}(\vec{x}_i, \vec{x}_{j_1}, \dots, \vec{x}_{j_d}) = \sum_{\ell=1}^d \vec{\varphi}(\vec{x}_i - \vec{x}_{j_\ell})$ with $\vec{\varphi}(0) = 0$, we have $\frac{\partial \vec{g}^{(d)}}{\partial \vec{x}_{j_\ell}}\big\rvert_{(\vec{s},\dots,\vec{s})} = -\mathbf{J}_\varphi(0)$ (line 445). Combining this with the positive sign from the repaired Eq. (A5) yields
  $$\delta\dot{\vec{x}}_i = \mathbf{J}_f\delta\vec{x}_i - \sum_{j=1}^n G_{ij}(t)\mathbf{J}_\varphi(0)\delta\vec{x}_j, \qquad \mathbf{G}(t) = \sum_{d=1}^D d\,q_d\,\mathbf{L}^{(d)}(t),$$
  and in modal coordinates
  $$\frac{d\delta\hat{\vec{x}}_\beta}{dt} = \sum_\alpha c_{\beta\alpha}(t)\delta\hat{\vec{x}}_\alpha + \left[\mathbf{J}_f - \mu^{(\beta)}(t)\mathbf{J}_\varphi(0)\right]\delta\hat{\vec{x}}_\beta.$$
  Printed Eqs. (A7) and (A9) carry the sign discrepancy from Eq. (A5) and write $+\sum_{j=1}^n G_{ij}(t)\mathbf{J}_\varphi(0)\delta\vec{x}_j$ and $+\mu^{(\beta)}(t)\mathbf{J}_\varphi(0)$. Since $\mu^{(\beta)}(t) \le 0$, the minus sign in $-\mu^{(\beta)}(t)\mathbf{J}_\varphi(0)$ makes $-\mu^{(\beta)}(t) \ge 0$, which is the stabilizing sign for diffusive coupling.
- **Lean formalization and counterexample**:
  - Repaired Fréchet derivative and modal Master Stability Equation: `additiveDifference_hasFDerivAt` in `Papers/arxiv-2307.04568/HigherOrderLaplacian.lean` and `additiveDifference_master_stability_iff` in `Papers/arxiv-2307.04568/MasterStability.lean`.
  - Compiling counterexample on $K_2$ (`n = 2`, `D = 1`, `q₁ = 1`, `φ = id`): `erratum_eq_A7_sign_counterexample` in `Papers/arxiv-2307.04568/StuartLandau.lean` (true coupling derivative equals `+1`, whereas printed Eq. (A7) gives `-1`).

### 3. Sign, Order-2 Multiplicity Factor, and Polar Matrix in Stuart-Landau Non-Invasive Linearization (Appendix A.1, Eqs. (A11)–(A12))

- **Source location**: `CarlettiEtAl.tex`, Appendix A.1 (`ssec:noninvass`), Eq. (A11) (`eq:linnoninv`, lines 487–493) and Eq. (A12) (`eq:linnoninv2`, lines 497–504).
- **Note**: For the coupled Stuart-Landau system with $g^{(1)}(w_1, w_2) = \varphi(w_1 - w_2)$ and $g^{(2)}(w_1, w_2, w_3) = \varphi(w_1 - w_2) + \varphi(w_1 - w_3)$, where $\varphi : \mathbb{C} \to \mathbb{C}$ satisfies $\varphi(0) = 0$ and $D\varphi(0) = \varphi'(0)\,\mathrm{id}_{\mathbb{C}}$ ($\varphi'(0) \in \mathbb{R}$), the exact polar linearization at the limit cycle $w_{\mathrm{LC}}(t) = \sqrt{\sigma_\Re/\beta_\Re}\,e^{i\omega t}$ is
  $$\frac{d}{dt}\begin{pmatrix}\rho_j \\ \theta_j\end{pmatrix} = \begin{pmatrix}-2\sigma_\Re & 0 \\ -2\beta_\Im \frac{\sigma_\Re}{\beta_\Re} & 0\end{pmatrix}\begin{pmatrix}\rho_j \\ \theta_j\end{pmatrix} - \varphi'(0)\sum_\ell \left(q_1 L^{(1)}_{j\ell} + 2 q_2 L^{(2)}_{j\ell}\right)\begin{pmatrix}1 & 0 \\ 0 & 1\end{pmatrix}\begin{pmatrix}\rho_\ell \\ \theta_\ell\end{pmatrix},$$
  and in modal coordinates with $\mathbf{G}(t) = q_1\mathbf{L}^{(1)}(t) + 2 q_2\mathbf{L}^{(2)}(t)$,
  $$\frac{d}{dt}\begin{pmatrix}\rho_\beta \\ \theta_\beta\end{pmatrix} = \sum_\alpha c_{\beta\alpha}\begin{pmatrix}\rho_\alpha \\ \theta_\alpha\end{pmatrix} + \left[\begin{pmatrix}-2\sigma_\Re & 0 \\ -2\beta_\Im \frac{\sigma_\Re}{\beta_\Re} & 0\end{pmatrix} - \varphi'(0)\mu^{(\beta)}\begin{pmatrix}1 & 0 \\ 0 & 1\end{pmatrix}\right]\begin{pmatrix}\rho_\beta \\ \theta_\beta\end{pmatrix}.$$
  Printed Eqs. (A11)–(A12) differ in three respects:
  1. They omit the factor $d = 2$ on $q_2 L^{(2)}_{j\ell}$ from $\mathbf{G}(t) = \sum_{d=1}^2 d\,q_d\,\mathbf{L}^{(d)}(t)$ (Eq. (A7)).
  2. They write $+$ instead of $-$ in front of $\varphi'(0)$.
  3. They write $\mathrm{diag}(1, -1)$ instead of the identity matrix $I_2 = \mathrm{diag}(1, 1)$. Because $D\varphi(0) = \varphi'(0)\,\mathrm{id}_{\mathbb{C}}$ commutes with multiplication by $e^{i\omega t}$, conjugating by the rotating polar frame preserves $I_2$; in fact, no time-independent $\mathbb{R}$-linear map $d\varphi : \mathbb{C} \to_{\mathbb{R}} \mathbb{C}$ can conjugate to $\varphi'\,\mathrm{diag}(1, -1)$ for all $t$ when $\omega \ne 0$ and $\varphi' \ne 0$.
- **Lean formalization and counterexamples**:
  - Repaired polar linearization and modal projection: `slAdditiveDifference_polar_hasFDerivAt` and `slAdditiveDifference_polar_master_stability_iff` in `Papers/arxiv-2307.04568/StuartLandau.lean`.
  - Compiling counterexamples and structural impossibility: `erratum_eq_A12_counterexample` (complete hypergraph on $n = 3$ nodes with $q_1 = q_2 = \varphi'(0) = 1$, giving `![0, 6]` vs `![0, 4]`), `erratum_eq_A13_counterexample` (parameters $\sigma = 1 + 4.3i$, $\beta = 1 + 1.1i$, $\mu^{(\beta)} = -2$, $\varphi'(0) = 1$, giving `![0, -11/5]` vs `![-4, -11/5]`), and `erratum_no_linear_deriv_gives_diag_one_neg_one` in `Papers/arxiv-2307.04568/StuartLandau.lean`.

### 4. Impossibility of a Non-Trivial Regular 3-Hypergraph on `n = 3` Nodes (Appendix B, Eq. (B6))

- **Source location**: `CarlettiEtAl.tex`, Appendix B (`sec:hypergraph`), Eqs. (B5)–(B6) (`hoi_lap`, `hyperedge_evolution`, lines 548–560).
- **Note**: For $n = 3$ nodes with the rotating orthonormal eigenbasis $\vec{\psi}^{(1)}, \vec{\psi}^{(2)}(t), \vec{\psi}^{(3)}(t)$ and eigenvalues $\Lambda^{(1)} = 0$, $\Lambda^{(2)} = -1$, $\Lambda^{(3)} = -2$, Eq. (B4) (`edge_evolution`, lines 540–546) correctly gives the three distinct off-diagonal pairwise Laplacian entries
  $$L^{(1)}_{01}(t) = \frac{1}{2} - \frac{1}{3}\cos\left(\frac{\pi}{3} + 2\Omega t\right), \quad L^{(1)}_{02}(t) = \frac{1}{2} + \frac{1}{3}\cos(2\Omega t), \quad L^{(1)}_{12}(t) = \frac{1}{2} - \frac{1}{3}\cos\left(\frac{\pi}{3} - 2\Omega t\right).$$
  On $n = 3$ nodes, however, there is only one unordered triple $\{0, 1, 2\}$, so every symmetric $3$-tensor $A^{(2)}(t)$ vanishing on tuples with repeated vertices satisfies $L^{(2)}_{ij}(t) = A^{(2)}_{012}(t)$ for every pair $i \ne j$. Thus $L^{(2)}_{01}(t) = L^{(2)}_{02}(t) = L^{(2)}_{12}(t)$ identically, whereas $L^{(1)}_{01}(t)$, $L^{(1)}_{02}(t)$, and $L^{(1)}_{12}(t)$ cannot all be equal for any $t \in \mathbb{R}$. Consequently, the regular-topology condition $\mathbf{L}^{(2)}(t) = \alpha_2 \mathbf{L}^{(1)}(t)$ has **no** solution on $n = 3$ nodes for any $\alpha_2 \ne 0$. In particular, setting $A^{(2)}_{012}(t) = 1 - \frac{2}{3}\cos(\frac{\pi}{3} + 2\Omega t)$ as in Eq. (B6) satisfies $L^{(2)}_{01}(t) = 2 L^{(1)}_{01}(t)$, but at $t = 0$ yields $L^{(2)}_{02}(0) = 2/3 \ne 5/3 = 2 L^{(1)}_{02}(0)$. By contrast, regular $3$-hypergraphs with $\mathbf{L}^{(2)}(t) = \alpha_2 \mathbf{L}^{(1)}(t)$ do exist for every $n \ge 4$.
- **Lean formalization, counterexample, and higher-order witnesses**:
  - Exact constancy of off-diagonal triadic Laplacian entries on $n = 3$, impossibility theorem for all $\Omega, t \in \mathbb{R}$ and $\alpha_2 \ne 0$, and explicit evaluation of Eq. (B6) at $t = 0$: `threeNode_triadic_laplacian_offDiag`, `threeNode_triadic_laplacian_diag`, `threeNode_regular_obstruction`, and `smallHg_eqB6_discrepancy` in `Papers/arxiv-2307.04568/SmallHypergraph.lean`.
  - Non-vacuity regular $3$-hypergraph witnesses on $n = 4$ (static, $\alpha_2 = 2$) and $n = 5$ (time-varying rotating eigenbasis with frequency $\Omega$ and arbitrary $\alpha_2 \ge 0$, constructed via Kneser graph $KG(5, 2)$ inversion): `fourNode_isRegularTopology`, `fourNodeEigenbasis`, `fiveNode_isRegularTopology`, `fiveNodeEigenbasis`, and `fiveNode_connectionMatrix_ne_zero` in `Papers/arxiv-2307.04568/SmallHypergraph.lean`.

## Source & Attribution

- **Title**: *Global synchronization on time-varying higher-order structures*
- **Author(s)**: Md Sayeed Anwar, Dibakar Ghosh, Timoteo Carletti
- **Copyright**: Copyright © 2023 Md Sayeed Anwar, Dibakar Ghosh, Timoteo Carletti (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2307.04568 (`arXiv:2307.04568v1`); arXiv cond-mat.stat-mech (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, propositions, theorems, counterexamples, and non-vacuity witnesses in this
formalization are proved **under standard Lean axioms** (`propext`, `Classical.choice`,
`Quot.sound`), with zero `sorry`s and zero additional axioms.

- **Formalized analytical content**:
  - General `(d + 1)`-body symmetric weighted interaction tensors, generalized `d`-degrees,
    generalized link strengths, symmetric negative-semidefinite higher-order Laplacians,
    synchronous orbit invariance under non-invasive couplings, and exact Fréchet derivatives
    along the synchronous manifold for general non-invasive, diffusive-like, and additive
    pairwise-difference couplings (Section II, Eqs. (1)–(9), and Appendix A, Eqs. (A1)–(A7)).
  - Exact reductions of the linearized coupled dynamics under natural coupling (`h^{(d)}(x,...,x) = h₁(x)`)
    and regular topologies (`L^{(d)} = α_d L^{(1)}`), skew-symmetry and null first row/column of the
    time-varying eigenvector connection matrix `c_{αβ}(t) = ⟨dφ^{(α)}/dt, φ^{(β)}⟩`, exact equivalence
    with the Generalized Master Stability Equation, decoupling of the synchronous mode, and closure
    of the transverse modes (Subsections II.A–II.B, Eqs. (10)–(18), and Appendix A, Eqs. (A8)–(A9)).
  - Coupled Stuart-Landau oscillators on time-varying hypergraphs: limit-cycle solution, exact
    nonlinear polar pullback equivalence, Fréchet linearizations and modal Master Stability
    Equations under regular topology and natural coupling, periodicity and continuity of the
    `4 × 4` transverse Floquet coefficient matrices, and repaired Appendix A.1 polar linearizations
    (Section III, Eqs. (19)–(26), and Appendix A.1, Eqs. (A10)–(A12)).
  - Coupled chaotic Lorenz oscillators on time-varying higher-order networks: componentwise ODE
    expansion, proof that the pairwise and triadic couplings fail natural coupling, synchronous
    orbit invariance, Fréchet Jacobians, and regular-topology Master Stability reduction
    (Section IV, Eq. (27)).
  - Explicit `3`-node rotating orthonormal eigenbasis and pairwise edge weights `A^{(1)}_{ij}(t) ∈ [1/6, 5/6]`,
    impossibility of a non-trivial `n = 3` regular `3`-hypergraph, and explicit static (`n = 4`)
    and time-varying (`n = 5`) regular `3`-hypergraph witnesses (Subsection III.A, Eq. (23), and
    Appendix B, Eqs. (B1)–(B6)).
- **Scope boundary**: Numerical Floquet/Lyapunov exponent level-set plots (Figs. 1–3, 5–8) and
  numerical ODE trajectory simulations (Figs. 4, 9) are empirical visualizations rather than
  formal theorems; the corresponding analytical Master Stability Equations and `4 × 4` Floquet
  coefficient matrices (`slRegTransverseFloquetMatrix`, `slNatTransverseFloquetMatrix`) are
  formalized in full.
- **Source discrepancies**: See `## Formalization Notes` for four mathematical
  discrepancies in Appendix A (Eqs. (A5), (A7), (A9), (A11)–(A12)) and Appendix B (Eq. (B6)),
  each documented with its amended theorem and a compiling counterexample.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv-2307.04568.lean` | Root umbrella module re-exporting all five submodules. |
| `Papers/arxiv-2307.04568/HigherOrderLaplacian.lean` | Symmetric interaction tensors, degrees, link strengths, higher-order Laplacians, synchronous orbit invariance, and Fréchet linearizations (Section II & Appendix A). |
| `Papers/arxiv-2307.04568/MasterStability.lean` | Natural coupling, regular topologies, time-varying eigenbases, connection matrix properties, and Generalized Master Stability Equation (Subsections II.A–II.B & Appendix A). |
| `Papers/arxiv-2307.04568/StuartLandau.lean` | Coupled Stuart-Landau limit cycle, polar pullback equivalence, regular-topology and natural-coupling Master Stability Equations, Floquet matrices, and Appendix A.1 formalization notes counterexamples (Section III & Appendix A.1). |
| `Papers/arxiv-2307.04568/LorenzSystem.lean` | Coupled Lorenz ODE, non-naturality proof, Fréchet Jacobians, and regular-topology transverse Master Stability system (Section IV). |
| `Papers/arxiv-2307.04568/SmallHypergraph.lean` | `3`-node rotating eigenbasis, pairwise edge evolution, `n = 3` regular `3`-hypergraph obstruction, and `n = 4`/`n = 5` regular `3`-hypergraph witnesses (Subsection III.A & Appendix B). |
