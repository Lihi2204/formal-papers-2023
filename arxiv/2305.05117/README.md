# Novel Structure-Preserving Schemes for Stochastic Klein–Gordon–Schrödinger Equations with Additive Noise (`arXiv:2305.05117v1`)

Lean 4 formalization of Jialin Hong, Baohui Hou, Liying Sun, and Xiaojing Zhang, *"Novel structure-preserving schemes for stochastic Klein–Gordon–Schrödinger equations with additive noise"* (`arXiv:2305.05117v1`, 2023).

All definitions and theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2305_05117`.

## Module Map

| Module | Paper Section | Contents |
|:--- |:--- |:--- |
| `Papers/arxiv_2305_05117/ContinuousProperties.lean` | Sections 1–2.2 | Complex/real SKGS formulations (`IsStochKGSComplexSol`, `IsStochKGSRealSol`), spatial $L^2([a,b])$/$H_0^1([a,b])$ inner products, continuous charge (`contCharge`) and energy (`contEnergy`), Lemma 2.1 (`avg_charge_evolution_cont`, `avg_charge_evolution_cont_complex`), and Lemma 2.2 (`avg_energy_evolution_cont`). |
| `Papers/arxiv_2305_05117/ContinuousSymplectic.lean` | Sections 2.3–2.4 | Infinite-dimensional stochastic Hamiltonian system (`idshsH`, `idshs_eq_skgs`) and symplectic conservation law (Lemma 2.3, `symplectic_conservation_cont`), stochastic multi-symplectic formulation (`msK`, `msL`, `msS`, `IsMultiSymplecticSol`, `multiSymplectic_iff_skgs`) and conservation law (Lemma 2.4, `multi_symplectic_conservation_cont`), plus non-vacuity domain witnesses. |
| `Papers/arxiv_2305_05117/DiscreteEnergyEngine.lean` | Section 3 (abstract) | Real inner-product space discrete charge/energy evolution engine (`discCharge`, `discEnergy`), two-stage `CEFD` splitting (`cefdFullStep_iff_split`), pathwise invariance (`cefdDetStep_charge_eq`, `cefdDetStep_energy_eq`), expectation induction (`cefd_avg_charge_general`, `cefd_avg_energy_general`), sharpness counterexample (`not_cefdLiteralStep_avg_energy_evolution`), and Remark 3.5 midpoint analysis (`mspRaw_avg_charge_evolution`, `mspCorrected_avg_charge_evolution`, `mspCorrected_avg_energy_evolution`). |
| `Papers/arxiv_2305_05117/DiscreteEnergyCharge.lean` | Section 3 (central difference) | Discrete $l^2_h$ inner product (`l2hInner`), Hadamard product (`hadamardMul`), scaled Dirichlet Laplacian (`centralDiffMatrix`), Theorem 3.1 (`semiDiscreteCD_avg_charge_evolution`), Theorem 3.2 (`semiDiscreteCD_avg_energy_evolution`, `semiDiscreteCD_avg_energy_evolution_omega_time`), Theorem 3.3 (`cefd_avg_charge_evolution`), Theorem 3.4 (`cefd_avg_energy_evolution`), and Remark 3.5 concrete counterexample (`not_mspRaw_avg_energy_evolution`). |
| `Papers/arxiv_2305_05117/SpectralAndFEM.lean` | Remarks 3.6–3.7 | Sine pseudo-spectral interpolation (`sineInterpBasis`, `sineInterpOp`, `sineSpectralDiffMatrix`, `isSymm_sineSpectralDiffMatrix`) and `CEFD-SPS` charge/energy evolution laws (Remark 3.6); $P_1$ Dirichlet finite element space $\mathcal{V}_h = \mathrm{unitP1Submodule}\,m$, symmetric discrete Laplacian (`femLaplacianOp`), projected product (`femProd`), and `CEFD-FEM` charge/energy evolution laws (Remark 3.7). |
| `Papers/arxiv_2305_05117/SymplecticRK.lean` | Section 4 (Example 4.1, Theorem 4.2) | Two-stage (`parametricSRK2Tableau`) and general $s$-stage $W$-transformation (`parametricSRKTableau`) parametric symplectic Runge–Kutta tableaux (Example 4.1) and discrete symplectic conservation laws for `SRK` and `FD-SRK` (Theorem 4.2, `srk_discrete_symplectic_conservation`, `fd_srk_discrete_symplectic_conservation`). |
| `Papers/arxiv_2305_05117/MultiSymplecticFD.lean` | Section 4 (`MSSD`, `MSFD`, Theorem 4.3) | Multi-symplectic semi-discretization (`IsMSSDSemiDiscrete`, `mssd_local_multi_symplectic_conservation`), fully-discrete `MSFD` scheme (`IsMSFDStep`), Theorem 4.3 local and global discrete multi-symplectic conservation laws (`msfd_local_multi_symplectic_conservation`, `msfd_global_symplectic_conservation`), and spatial-flux necessity counterexample (`not_msfd_temporal_symplectic_alone`). |

## Scope & Notes

- Every theoretical definition, lemma, theorem, remark, and example in Sections 2–4 of `arXiv:2305.05117v1` is formalized and proved in Lean 4 under standard Lean axioms. Section 5 of the preprint reports empirical Monte Carlo convergence and long-time simulation plots rather than mathematical theorems and is therefore outside formal theorem scope.
- Discrepancies identified in Sections 2–4 (the deterministic $\Delta t^2$ vs. pathwise $\frac{1}{2}\Delta t((\Delta B_0^n)^2 + (\Delta B_1^n)^2)$ correction in Eqs. (3.11c)/(3.19c)/(3.21c), the midpoint coupling and noise-drift terms in Remark 3.5 Eq. (3.15), the omitted spatial difference flux in Theorem 4.3, the initial velocity scaling $v_0 = \frac{1}{2}\mu_0$ in Lemma 2.2, and minor notation typos) are documented with compiling counterexamples and amended formulations in `## Formalization Notes`.

## Formalization Notes

The notes below record mathematical discrepancies identified in the compiled LaTeX source (`SKGSAdd.tex`, `arXiv:2305.05117v1`, by Jialin Hong, Baohui Hou, Liying Sun, and Xiaojing Zhang) during Lean 4 formalization, together with compiling counterexamples and sharp amended formulations.

### 1. Pathwise Quadratic Brownian Increment in the `CEFD`, `CEFD-SPS`, and `CEFD-FEM` Velocity Updates

- **Compiled location**: `SKGSAdd.tex`, Eq. (3.11c) (line 504), Eq. (3.19c) (line 682), and Eq. (3.21c) (line 746).
- **Note**: In the fully-discrete velocity update for $\mathbf{V}_M^n$, the preprint writes the deterministic term
  $$\Delta t^2 C_1^2 \boldsymbol{\eta}_1 \cdot \boldsymbol{\eta}_1$$
  (and $\Delta t C_1 \mathcal{P}_h(\dots + C_1 \Delta t (\mathcal{P}_h \eta_1)^2)$ in Eq. (3.21c)) in place of the pathwise quadratic Brownian increment
  $$\frac{1}{2} \Delta t \bigl((\Delta B_0^n)^2 + (\Delta B_1^n)^2\bigr) C_1^2 \boldsymbol{\eta}_1 \cdot \boldsymbol{\eta}_1.$$
  While $\mathbb{E}\bigl[\frac{1}{2}((\Delta B_0^n)^2 + (\Delta B_1^n)^2)\bigr] = \Delta t$, substituting the deterministic expectation $\Delta t^2$ omits the random cross-correlation between $(\Delta B_0^n)^2 + (\Delta B_1^n)^2$ and the state $\mathbf{U}_M^n$ produced in the one-step energy identity (Eq. (3.14)), violating the exact discrete averaged energy evolution law in Theorem 3.4, Remark 3.6, and Remark 3.7 whenever $C_1 \ne 0$, $\boldsymbol{\eta}_1 \ne 0$, and $\mathbf{U}_M^0$ is not orthogonal to $\boldsymbol{\eta}_1 \cdot \boldsymbol{\eta}_1$.
- **Counterexample and formalization**:
  - `not_cefdLiteralStep_avg_energy_evolution` (`Papers/arxiv_2305_05117/DiscreteEnergyEngine.lean`) constructs a deterministic single-step pathwise energy counterexample (with $\Delta B_0 = 2$ and $\Delta B_1 = 0$) where the literal deterministic $\Delta t^2$ velocity update fails the one-step energy evolution identity.
  - Replacing $\Delta t^2 C_1^2 \boldsymbol{\eta}_1 \cdot \boldsymbol{\eta}_1$ by $\frac{1}{2}\Delta t((\Delta B_0^n)^2 + (\Delta B_1^n)^2) C_1^2 \boldsymbol{\eta}_1 \cdot \boldsymbol{\eta}_1$ restores exact pathwise cancellation in the deterministic Crank–Nicolson/midpoint stage and yields the exact averaged energy evolution laws proved in `cefd_avg_energy_evolution` (`Papers/arxiv_2305_05117/DiscreteEnergyCharge.lean`), `cefdSPS_avg_energy_evolution`, and `cefdFEM_avg_energy_evolution` (`Papers/arxiv_2305_05117/SpectralAndFEM.lean`).

### 2. Implicit Midpoint Scheme `MSP` Velocity Coupling and Noise-Drift Terms

- **Compiled location**: `SKGSAdd.tex`, Remark 3.5, Eqs. (3.15a)–(3.15d) (lines 619–632).
- **Note**: Remark 3.5 states that the midpoint scheme in Eqs. (3.15a)–(3.15d) *"preserves both the averaged energy evolution law and averaged charge evolution law via similar arguments"*. As printed, Eqs. (3.15a)–(3.15d) fail exact discrete averaged energy preservation for two independent reasons:
  1. Even in the deterministic zero-noise regime ($C_1 = C_2 = 0$), Eq. (3.15c) evaluates the quadratic Schrödinger coupling at the previous step $\frac{1}{2}(\mathbf{P}_M^{n-1} \cdot \mathbf{P}_M^{n-1} + \mathbf{Q}_M^{n-1} \cdot \mathbf{Q}_M^{n-1})$ rather than the midpoint average $\frac{1}{4}\bigl((\mathbf{P}_M^n + \mathbf{P}_M^{n-1}) \cdot (\mathbf{P}_M^n + \mathbf{P}_M^{n-1}) + (\mathbf{Q}_M^n + \mathbf{Q}_M^{n-1}) \cdot (\mathbf{Q}_M^n + \mathbf{Q}_M^{n-1})\bigr)$ (or the one-step split $\overline{\mathbf{P}}_M^1 \cdot \overline{\mathbf{P}}_M^1 + \overline{\mathbf{Q}}_M^1 \cdot \overline{\mathbf{Q}}_M^1$).
  2. In the stochastic regime, Eq. (3.15d) includes the half-step noise drift $\frac{1}{2}\Delta t C_2 \boldsymbol{\eta}_2 \Delta B_2^n$ in $\mathbf{U}_M^n$ without the matching $\frac{1}{2}\Delta t C_2 \boldsymbol{\eta}_2 \Delta B_2^n$ midpoint shifts in Eqs. (3.15a)–(3.15c), and uses $\Delta t^2 C_1^2 \boldsymbol{\eta}_1 \cdot \boldsymbol{\eta}_1$ in place of $\frac{1}{2}\Delta t((\Delta B_0^n)^2 + (\Delta B_1^n)^2)C_1^2 \boldsymbol{\eta}_1 \cdot \boldsymbol{\eta}_1$.
- **Counterexample and formalization**:
  - `not_mspRaw_avg_energy_evolution` (`Papers/arxiv_2305_05117/DiscreteEnergyCharge.lean`) constructs an explicit deterministic witness ($C_1 = C_2 = 0$, $\Delta t = 1$, $m = 1$, $h = 1$, $\mathbf{A} = [-2]$, initial state $(1, 0, 0, 0)$) solving raw Eqs. (3.15a)–(3.15d) whose discrete Hamiltonian changes from $\mathcal{H}^0 = -4$ to $\mathcal{H}^1 = -27/7 \ne -4$.
  - `mspCorrected_avg_charge_evolution` and `mspCorrected_avg_energy_evolution` (`Papers/arxiv_2305_05117/DiscreteEnergyEngine.lean`) prove exact discrete averaged charge and energy evolution laws for the midpoint-corrected scheme (`IsMSPCorrectedStep`).

### 3. Omitted Spatial Difference Flux in Theorem 4.3 (Local Discrete Multi-Symplectic Conservation)

- **Compiled location**: `SKGSAdd.tex`, Section 4, Theorem 4.3 and its proof (line 1018).
- **Note**: The printed statement of Theorem 4.3 omits the spatial difference flux term and asserts the purely temporal relation
  $$\frac{1}{\Delta t}\bigl(2\,\mathrm{d}Q_i^1 \wedge \mathrm{d}P_i^1 + \mathrm{d}R_i^1 \wedge \mathrm{d}U_i^1 - 2\,\mathrm{d}Q_i^0 \wedge \mathrm{d}P_i^0 - \mathrm{d}R_i^0 \wedge \mathrm{d}U_i^0\bigr) = 0$$
  at each individual spatial node $i$. Pointwise at a single node, this purely temporal identity does not hold when spatial coupling via $\delta_x$ is present. In addition, the proof on line 1018 omits factors of $2$ in the discrete stage sum (alongside a stray $dt$).
- **Counterexample and formalization**:
  - `not_msfd_temporal_symplectic_alone` (`Papers/arxiv_2305_05117/MultiSymplecticFD.lean`) exhibits an explicit `MSFD` step and variation where the purely temporal symplectic difference at a single node equals $16/5 \ne 0$.
  - `msfd_local_multi_symplectic_conservation` (`Papers/arxiv_2305_05117/MultiSymplecticFD.lean`) repairs Theorem 4.3 by restoring the omitted spatial difference flux term $+\sum_{m} b_m \kappa_{\mathrm{MS},i}^{\wedge,m} = 0$, establishing the exact local discrete multi-symplectic conservation law.
  - `msfd_global_symplectic_conservation` and `centralDiff1_msfd_global_symplectic_conservation` (`Papers/arxiv_2305_05117/MultiSymplecticFD.lean`) prove exact global temporal symplectic conservation when summed over interior nodes under Dirichlet boundary conditions and a skew-adjoint spatial difference operator $\delta_x$.

### 4. Initial Velocity Scaling in Lemma 2.2

- **Compiled location**: `SKGSAdd.tex`, Section 2.2, Lemma 2.2 and its proof (lines 219 and 228).
- **Note**: By definition in Eq. (2.2) (line 179), $v := \frac{1}{2}u_t$ with initial condition $v(0) = \frac{1}{2}\mu_0$, so the initial continuous energy $\mathbf{H}(\varphi_0, u_0, v(0))$ contains $4\|v(0)\|^2 = \|\mu_0\|^2$. In Lemma 2.2, however, the statement writes $\mathbf{H}(\varphi_0, u_0, \mu_0)$ (line 219), and the proof writes $\|v(t)\|^2 = \|\mu_0\|^2 + \dots$ and $4\|\mu_0\|^2$ (line 228) in place of $\|v(0)\|^2$ and $4\|v(0)\|^2 = \|\mu_0\|^2$.
- **Formalization**: `avg_energy_evolution_cont` (`Papers/arxiv_2305_05117/ContinuousProperties.lean`) repairs this initial-condition scaling slip by evaluating `contEnergy` at $v_0 = \frac{1}{2}\mu_0$, consistent with Eq. (2.2) and `contEnergy_real_form`.

### 5. Minor Notation Typographical Slips in `SKGSAdd.tex`

The following minor typographical slips in `SKGSAdd.tex` are resolved consistently in the formalization:

- **Section 2.3 (line 302)**: Writes $\mathrm{d}\mu_0 \wedge \mathrm{d}u_0$ for $\mathrm{d}v(0) \wedge \mathrm{d}u(0)$, where $v(0) = \frac{1}{2}\mu_0$ (line 179).
- **Proof of Theorem 3.3 (line 529)**: Writes $B_0(h) - B_0(0)$ in place of $B_0(\Delta t) - B_0(0)$ for the first time step $t_1 = \Delta t$.
- **Example 4.1 (line 844)**: Prints $U^{n,1} = U^{n-1} + \dots$ a second time in place of $U^{n,2} = U^{n-1} + \dots$.
- **Eqs. (4.4a)–(4.4b) (lines 965–967)**: Both equations print $+ C_1 \eta_1(x_i) \Delta B_1^n$ inside the negated stage sum $-\sum(\cdots)$ (yielding $-C_1 \eta_1(x_i) \Delta B_1^n$), whereas Eq. (4.3) (line 949) has $+C_1 \eta_1(x_i) \dot{B}_1(t)$ (matching Eqs. (4.4c)–(4.4d), where $-C_1 \eta_1(x_i) \Delta B_0^n$ sits inside $+\sum(\cdots)$); Eq. (4.4a) also prints $U_i^n Q_i^{n,l}$ (with a stray parenthesis) in place of $U_i^{n,l} Q_i^{n,l}$.
- **Eqs. (4.4g)–(4.4h) (lines 977–979)**: Prints $R_i^0$ on the right-hand side of step $n$ in place of $R_i^{n-1}$.
- **Proof of Theorem 4.3 (line 1018)**: Omits factors of $2$ in the stage sum (noted in Section 3 above) and contains a stray $dt$ at the end of the discrete stage sum.

## Source & Attribution

- **Title**: *Novel structure-preserving schemes for stochastic Klein--Gordon--Schr\"odinger equations with additive noise*
- **Author(s)**: Jialin Hong, Baohui Hou, Liying Sun, Xiaojing Zhang
- **Copyright**: Copyright © 2023 Jialin Hong, Baohui Hou, Liying Sun, Xiaojing Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2305.05117 (`arXiv:2305.05117`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
