# Formalization of `arXiv:2302.04543v4`: Noisy Qudit vs Multiple Qubits

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization of the analytical theory in Denis Janković, Jean-Gabriel Hartmann, Mario Ruben, and Paul-Antoine Hervieux, *Noisy Qudit vs Multiple Qubits: Conditions on Gate Efficiency for Enhancing Fidelity* (`arXiv:2302.04543v4`), inside `namespace Papers.arxiv_2302_04543`.

## Formalization Notes

The notes below record discrepancies verified against compiled text in `aipsamp.tex` (`arXiv:2302.04543v4`, *Noisy Qudit vs Multiple Qubits: Conditions on Gate Efficiency for Enhancing Fidelity*). Each entry below is accompanied by a compiling Lean counterexample on genuine quantum-mechanical carriers (`Fin 2` density matrices, Hermitian Hamiltonians, and spin collapse operators) and the corresponding amended statement in [`HigherOrderExpansion.lean`](Papers/arxiv_2302_04543/HigherOrderExpansion.lean).

### 1. Missing `1/2` factor in the `(2, 2)` bivariate expansion coefficient (`eq:(gammat)2`, Appendix B.2)

- **Source location (`arXiv:2302.04543v4`)**: `aipsamp.tex`, Appendix B.2, lines 941–944 (equation `eq:(gammat)2` for $\rho_{22}$).
- **Note**: Equation (`eq:(gammat)2`) states $\rho_{22} = \mathcal{D}[\rho_{11}] = \mathcal{D}[\mathcal{D}[\rho^*]]$. From the general bivariate recurrence (line 936) at $l = k = 2$, $2\rho_{22} = -i[H, \rho_{21}] - \dot{\rho}_{21} + \mathcal{D}[\rho_{11}]$, together with $\rho_{21} = 0$ (line 929), the left-hand factor of $2$ gives $\rho_{22} = \frac{1}{2}\mathcal{D}[\rho_{11}] = \frac{1}{2}\mathcal{D}[\mathcal{D}[\rho^*]]$. Consistently, for $H = 0$, the exact exponential expansion (line 965) gives $\rho_{22} = \frac{1}{2!}\mathcal{D}^2[\rho^*]$.
- **Counterexample and formalization**: `erratum_rho22_paper_formula_ne` witnesses on `Fin 2` with pure state $\rho_0 = |0\rangle\langle 0|$, $H = 0$, and $L = X$ that $(\mathcal{D}[\mathcal{D}[\rho_0]])_{00} = 2 \neq 1 = \frac{1}{2}(\mathcal{D}[\mathcal{D}[\rho_0]])_{00}$. The sharp amended definitions and theorems are `rhoPerturb22`, `two_smul_rhoPerturb22_eq`, `rhoPerturb22_zero_ham`, `erratum_rho22_repair`, and `expLindbladPropagator_sub_rhoApprox_bound`.

### 2. Missing dissipator `\mathcal{D}` in the commutator term of `\rho_{12}` (Appendix B.2, line 948)

- **Source location (`arXiv:2302.04543v4`)**: `aipsamp.tex`, Appendix B.2, lines 946–949.
- **Note**: The displayed equation at line 948 writes $\rho_{12} = \frac{i}{2}\left(\mathcal{D}[[H,\rho^*]] - [H,\rho^*]\right)$. Substituting $\rho_{11}(t) = \mathcal{D}[\rho^*(t)]$ and $\dot{\rho}^* = -i[H, \rho^*]$ into the recurrence $2\rho_{12} = -i[H,\rho_{11}] - \dot{\rho}_{11}$ (line 932) yields $2\rho_{12} = -i[H,\mathcal{D}[\rho^*]] + i\mathcal{D}[[H,\rho^*]]$, so the second term must be $[H, \mathcal{D}[\rho^*]]$ rather than $[H, \rho^*]$, giving $\rho_{12} = \frac{i}{2}\left(\mathcal{D}[[H,\rho^*]] - [H,\mathcal{D}[\rho^*]]\right)$.
- **Counterexample and formalization**: `erratum_rho12_paper_formula_ne` witnesses on `Fin 2` with pure state $\rho_0 = |0\rangle\langle 0|$, Hermitian Hamiltonian $H = X$, and $L = Z$ (where $\mathcal{D}_Z[\rho_0] = 0$) that the $(0, 1)$ entry of $\frac{i}{2}(\mathcal{D}[[H,\rho_0]] - [H,\rho_0])$ is $\frac{3}{2}i$, whereas the true coefficient $\rho_{12}(0)$ has $(0,1)$ entry $i$. The sharp amended formula and recurrence verification are proved in `rhoPerturb12`, `two_smul_rhoPerturb12_eq`, `erratum_rho12_repair`, and `expLindbladPropagator_sub_rhoApprox_bound`.

### 3. Ordinary trace square vs. squared modulus in the Haar second-moment derivation (Appendix A.4, lines 886–887)

- **Source location (`arXiv:2302.04543v4`)**: `aipsamp.tex`, Appendix A.4, lines 884–903 (section `apdx:haarweingarten`).
- **Note**: Line 886 expands $\int dU \, \mathrm{Tr}(U\rho U^\dagger M)^2$ (with $M_{mi} M_{pk}$ in line 887), and after applying the Weingarten formula (lines 891–899) asserts the modulus-squared identity $\int d\rho \, |\mathrm{Tr}(\rho M)|^2 = \frac{1}{d(d+1)}(\mathrm{Tr}(M^\dagger M) + |\mathrm{Tr}(M)|^2)$ (line 902). For general non-Hermitian collapse operators $M$ (such as the spin raising operator $M = J_+$ used in Section 3.3), $\mathrm{Tr}(U\rho U^\dagger M)^2 \neq |\mathrm{Tr}(U\rho U^\dagger M)|^2$; the derivation of line 902 requires $|\mathrm{Tr}(U\rho U^\dagger M)|^2 = \mathrm{Tr}(U\rho U^\dagger M)\mathrm{Tr}(U\rho U^\dagger M^\dagger)$ (replacing $M_{pk}$ by $(M^\dagger)_{pk} = \overline{M_{kp}}$).
- **Counterexample and formalization**: `erratum_weingarten_sq_ne` witnesses on `Fin 2` with pure state $\rho = |0\rangle\langle 0|$ and $M = J_+ = E_{01}$ that $\int_{U(2)} \mathrm{Tr}(U\rho U^\dagger M)^2 \, dU = 0$, whereas $\frac{1}{2(2+1)}(\mathrm{Tr}(M^\dagger M) + \mathrm{Tr}(M)^2) = \frac{1}{6}$. The repaired modulus-squared identity is proved for all finite nonempty dimensions and arbitrary matrices $M$ in `Matrix.integral_unitaryGroup_normSq_trace_conj_mul` and instantiated in `erratum_weingarten_normSq_repair` and `integral_unitaryGroup_normSq_trace_conj_mul_eq`.

## Source & Attribution

- **Title**: *Noisy Qudit vs Multiple Qubits : Conditions on Gate Efficiency for Enhancing Fidelity*
- **Author(s)**: Denis Janković, Jean-Gabriel Hartmann, Mario Ruben, Paul-Antoine Hervieux
- **Copyright**: Copyright © 2023 Denis Janković, Jean-Gabriel Hartmann, Mario Ruben, Paul-Antoine Hervieux (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2302.04543 (`arXiv:2302.04543v4`); DOI: https://doi.org/10.1038/s41534-024-00829-6; arXiv quant-ph
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Canonical carriers**: Quantum states, operators, channels, Haar averaging, and gate/process fidelities are modeled directly on canonical `Mathlib`, `TauCeti`, and `PaperLib` types (`Matrix d d ℂ`, `Matrix.unitaryGroup d ℂ`, `TauCeti.haarProb`, `Matrix.IsDensityMatrix`, `Matrix.IsQuantumChannel`, `Matrix.IsTracePreservingMap`, `Matrix.krausChannel`, `Matrix.unitaryChannel`, `Matrix.subsystemLift`, `Matrix.averageGateFidelity`, `Matrix.processFidelity`, `CFC.sqrt`, `NormedSpace.exp`, and `QuantumInformation.pauliZMat` / `pauliXMat` / `pauliYMat`).
- **Scope boundaries**: All analytical derivations, equations, inequalities, Table 1 exact ratios, and Appendix calculations of `arXiv:2302.04543v4` (`aipsamp.tex`, lines 214–599 and 802–966) are formalized. Numerical QuTiP/SciPy/GRaPE simulation plots (Sections 3.1–3.2, Methods, Figs. 2–8, and Appendix B.1 Fig. 9) and literature hardware values in Table II (`tab:platforms`) are empirical/computational figures outside the formal mathematical scope. Three compiled-source formula discrepancies in the higher-order and Haar-average appendices are documented with compiling counterexamples and amended statements in `## Formalization Notes`.

## Source-to-Module Mapping

| Paper Section / Topic | Compiled TeX (`aipsamp.tex`) | Lean Module(s) |
|:--- |:--- |:--- |
| Haar 2nd-moment Weingarten calculus & Horodecki/Nielsen fidelity identities | `ssec:2:avgafid`, `apdx:haarweingarten` | [`PaperLib/InformationTheory/UnitaryDesign/SecondMomentExt.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/InformationTheory/UnitaryDesign/SecondMoment.lean), [`GateFidelity.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/InformationTheory/UnitaryDesign/GateFidelity.lean) |
| Core Lindblad, fidelity, Kraus, spin-`j`, multipartite & slope definitions | Secs. 2.1–2.4, 3.3–3.4, App. A | [`Defs.lean`](Papers/arxiv_2302_04543/Defs.lean) |
| Lindblad semigroup positivity/TP, pure-state Jozsa reduction, fluctuation-dissipation theorem (`eq:flucdissip`) | Sec. 2.1 (`L217–L260`), App. A.1 (`L809–L831`) | [`FluctuationDissipation.lean`](Papers/arxiv_2302_04543/FluctuationDissipation.lean) |
| First-order Kraus & semigroup AGI for single qudit, traceless gauge, spin-`j` dephasing (`d(d-1)/12`), orthogonal traceless additivity (`J_x`, `J_y`, `J_+`, `J_x+J_y+J_z`) | Sec. 2.2 (`L261–L325`), App. A.2 (`L832–L854`), Sec. 3.3 (`L489–L501`) | [`SingleQuditAGI.lean`](Papers/arxiv_2302_04543/SingleQuditAGI.lean) |
| Multi-qubit & multi-qudit AGI slopes (`eq:avEqubits`, `eq:d^Ngene`), critical ratio `(d^2-1)/(3 log₂ d)` (`eq:conditionT2`, `eq:conditionT2d^N`), scaling conservation, Table 1 (`tab:specdvb`) | Sec. 2.3 (`L326–L400`), App. A.3 (`L855–L870`), Sec. 3.4 (`L502–L578`) | [`QuditVsQubits.lean`](Papers/arxiv_2302_04543/QuditVsQubits.lean) |
| Haar-averaged variance (`eq:haarmeanfull`), averaged FD reconciliation (`L405`), Horodecki process infidelity (`eq:process_Jz`, `eq:process_Jz_qubits`), arbitrary-`H` multi-qudit extensions | Sec. 2.4 (`L401–L432`), App. A.4 (`L871–L906`) | [`HaarAndProcessFidelity.lean`](Papers/arxiv_2302_04543/HaarAndProcessFidelity.lean) |
| Vanishing-`H` exponential series (`eq:(gammat)k`), bivariate ODE recurrences, fifth-order Duhamel bound (`eq:gammat2`), and compiled formalization notes witnesses | App. B.2 (`L919–L966`), App. A.4 (`L886–L887`) | [`HigherOrderExpansion.lean`](Papers/arxiv_2302_04543/HigherOrderExpansion.lean), `## Formalization Notes` |
