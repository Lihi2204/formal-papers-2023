# Lean 4 Formalization of `arXiv:2303.05908v3`

Formalization in Lean 4 (`v4.36.0`) of S. V. Talalov, *"The turbulence development at its initial stage: a scenario based on the idea of vortices decay"* (`arXiv:2303.05908v3`), verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero extra axioms.

## Source & Attribution

- **Title**: *The turbulence development at its initial stage: a scenario based on the idea of vortices decay*
- **Author(s)**: S. V. Talalov
- **Copyright**: Copyright © 2023 S. V. Talalov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2303.05908 (`arXiv:2303.05908v3`); DOI: https://doi.org/10.1063/5.0145537; Phys. Fluids 35, 045132 (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all mathematical definitions, constructions, calculations, and claims of Sections 2–5 of `Talalov_2023_revised2.tex` (`arXiv:2303.05908v3`), including the binary vortex-decay branching diagram (`vortices.eps`, Fig. 1), under standard Lean axioms. Section 1 (introduction and literature review) and Section 6 (concluding remarks on future extensions, including an informal partition-function remark $\mathcal{Z} = \mathrm{Tr}\exp(-\hat{H}/(\mathsf{k}_B \mathsf{T}))$, ring-shape perturbations, unification, and knotted vortices) consist of prose discussion without proved claims.

Three statement discrepancies in the compiled source text are refuted by explicit counterexamples on the paper's intended carriers and repaired by sharp formulations verified across downstream proofs; see [Formalization Notes](#formalization-notes).

## Module Map

Root re-export module: [Papers/arxiv_2303_05908.lean](Papers/arxiv_2303_05908/) (`Papers.arxiv_2303_05908`).

| Module | Source Section | Mathematical Content |
| :--- | :--- | :--- |
| [ClassicalFilament.lean](Papers/arxiv_2303_05908/ClassicalFilament.lean) | Section 2 (Eqs. (1)–(2), core-flow display) | Dimensional constants, reference mass and Galilei coupling scales, modified local induction equation, circular ring solution, filament kinematics, and internal core flow. |
| [CanonicalRingCoords.lean](Papers/arxiv_2303_05908/CanonicalRingCoords.lean) | Section 2 (Eqs. (3)–(7)) | Hydrodynamic momentum integral, harmonic-oscillator variables $(\varpi, \chi)$, canonical coordinate bijection, extended Galilei algebra $\widetilde{\mathcal{G}}_3$ Casimir invariants, and classical Hamiltonian. |
| [SingleVortexSpace.lean](Papers/arxiv_2303_05908/SingleVortexSpace.lean) | Section 3 (Eq. (8)) | Single-vortex Hilbert space $\boldsymbol{H}_1 = L^2(\mathbb{R}^3) \widehat{\otimes} \ell^2(\mathbb{N})$, oscillator ladder operators $\hat{b}, \hat{b}^+$, CCR, and mode decomposition. |
| [SingleVortexHamiltonian.lean](Papers/arxiv_2303_05908/SingleVortexHamiltonian.lean) | Section 3 | Quantization postulates for position, momentum, and $b$, self-adjoint single-vortex Hamiltonian $\hat{H}_1$, internal level spacing, and purely continuous spectrum. |
| [CoveringFockSpace.lean](Papers/arxiv_2303_05908/CoveringFockSpace.lean) | Section 3 | Symmetric $N$-vortex sectors $\boldsymbol{H}_N$, bosonic Fock space $\mathfrak{H}$, covering space $\mathfrak{H}' = \mathfrak{H}_{pq} \widehat{\otimes} \mathfrak{H}_{int}$, unbounded tensor operators, and mode ladder operators. |
| [SectorEmbeddings.lean](Papers/arxiv_2303_05908/SectorEmbeddings.lean) | Section 3 (Eq. (9)) | Completed tensor rearrangements, isometric embeddings `vortexSectorToTensorCovering` and `symProdSectorToVortexSector`, unitary equivalences for $N = 0, 1$, and $N = 2$ non-embedding proof. |
| [ManyVortexHamiltonian.lean](Papers/arxiv_2303_05908/ManyVortexHamiltonian.lean) | Sections 3–5 (Eqs. (11)–(15)) | Free Hamiltonian $\hat{H}_0 = \mathrm{d}\Gamma(\hat{H}_1)$, continuous spectrum, energy-shell approximate eigenvectors, unitary group $e^{-i\tau\hat{H}_0/\hbar}$, initial state $|\boldsymbol{1}_f\rangle$, and positive energy uncertainty $\delta\mathcal{E}_f$. |
| [SplittingOperator.lean](Papers/arxiv_2303_05908/SplittingOperator.lean) | Section 4 (Eqs. (19)–(20)) | Number operator $\Omega_0$, normal-ordered $:\Omega_0^r:$, spherical-shell coarea pairing and mollified $\delta$-limit for $\Omega_1$, and vanishing of $:\Omega_1 \Omega_0^{n-1}:$ on sectors $m < n$. |
| [DecaySchedule.lean](Papers/arxiv_2303_05908/DecaySchedule.lean) | Sections 4–5 (Eq. (16), Eqs. (27)–(30)) | Decay count $N = \lfloor t/\mathsf{t^v}\rfloor - 1$, survival/decay probabilities $p_1, w_1, w_k$, repaired scenario weight $w = \prod_{k=1}^N w_k$, and $k = 0$ product counterexample. |
| [SaffmanCore.lean](Papers/arxiv_2303_05908/SaffmanCore.lean) | Section 5 (Eq. (31), lifetime display $F(\eta)$, Eqs. (32)–(33)) | Tennekes rotation period, Saffman thin-core radius, lifetime function $F(\eta)$ and unique maximum $\mathsf{t^v}_{\max} = 32\pi t_0/(\beta_1 e)$, and Heisenberg cutoff $\Delta\mathsf{t}$. |
| [BornEvolution.lean](Papers/arxiv_2303_05908/BornEvolution.lean) | Section 4 (Eqs. (17)–(18), Eqs. (21)–(25), Fig. 1) | Channel operators $U_{n \to n+1}$, temporal orthogonality, interaction operators $V_n$, interleaved first-Born Dyson factorization (independent of $\xi_i$), evolved state $|\Psi(t)\rangle$, sharp support $\bigoplus_{k=1}^{N+1}\boldsymbol{H}_k$, and $N = 1, 2$ counterexamples to the $\bigoplus_{k=1}^N\boldsymbol{H}_k$ bound. |
| [DensityMatrix.lean](Papers/arxiv_2303_05908/DensityMatrix.lean) | Section 5 (Eq. (26), Eq. (30), Eq. (33)) | Bochner-integrable trace-class density matrix $\hat{\rho}(t) \in \mathrm{TraceClassEnd}(\mathfrak{H})$, simplex equivalence, positivity, self-adjointness, trace positivity, normalized `IsDensityState`, sector localization, $k = 0$ vanishing corollary, and non-degenerate witness. |

## Formalization Notes

All three discrepancies below are formally refuted under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and replaced in downstream constructions by their sharp forms. All entries reference the compiled source `Talalov_2023_revised2.tex` (`arXiv:2303.05908v3`).

1. **Factor tensor products vs. $N$-vortex symmetrization (`Talalov_2023_revised2.tex:242,253,261`, Section 3, Eq. (9))**: `Papers.arxiv_2303_05908.not_exists_isometry_vortexSector_two_to_symCovering` proves no linear isometry maps $\boldsymbol{H}_2$ into the symmetric-product sector $\overline{\mathrm{Sym}^2(\boldsymbol{H}_{pq}) \otimes \mathrm{Sym}^2(\boldsymbol{H}_b)}$; repaired by the isometric embeddings `vortexSectorToTensorCovering` and `symProdSectorToVortexSector` (unitary for $N = 0, 1$).
2. **Upper sector bound for the evolved state (`Talalov_2023_revised2.tex:473`, Section 4)**: `Papers.arxiv_2303_05908.evolvedState_erratum_counterexample_one` and `evolvedState_erratum_counterexample_two` refute $|\Psi(t)\rangle \in \bigoplus_{k=1}^N \boldsymbol{H}_k$ for $N = 1, 2$; repaired by `evolvedState_support`, proving $|\Psi(t)\rangle \in \bigoplus_{k=1}^{N+1} \boldsymbol{H}_k$ in agreement with line 471 and Fig. 1 (`vortices.eps`).
3. **Lower product index in Eq. (30) (`Talalov_2023_revised2.tex:540`, Section 5)**: `Papers.arxiv_2303_05908.zeroIndex_product_eq_zero`, `zeroIndex_product_counterexample`, and `zeroIndex_densityMatrix_eq_zero` show that starting the product in Eq. (30) at $k = 0$ with $t_{-1} = t_0 = 0$ makes $w$ and $\hat{\rho}(t)$ identically zero; repaired by `scenarioDecayWeight` ($k = 1, \dots, N$), matching the preceding prose on line 529 and yielding strictly positive trace (`traceClassTraceCLM_turbulentDensityMatrix_pos`, `canonicalTurbulentDensityMatrix_nondegenerate_witness`).

### 1. Symmetrization vs. Factor Tensor Products in $N$-Vortex Sectors (Section 3)

- **Location**: `Talalov_2023_revised2.tex:242,253,261` (Section 3, Eq. (9), `arXiv:2303.05908v3`).
- **Discrepancy**: The text identifies the $N$-vortex Hilbert sector $\boldsymbol{H}_N = \mathrm{Sym}^N(\boldsymbol{H}_1)$ with $\mathfrak{H}_{pq}^N \otimes \mathfrak{H}_b^N \subset \mathfrak{H}_{pq} \otimes \mathfrak{H}_{int} = \mathfrak{H}'$, writing bosonic symmetric products across momentum and oscillator factors separately. For $N \ge 2$, symmetrizing $\boldsymbol{H}_1 = \boldsymbol{H}_{pq} \widehat{\otimes} \boldsymbol{H}_b$ decomposes by Schur–Weyl duality into $(\mathrm{Sym}^2 \boldsymbol{H}_{pq} \widehat{\otimes} \mathrm{Sym}^2 \boldsymbol{H}_b) \oplus (\bigwedge^2 \boldsymbol{H}_{pq} \widehat{\otimes} \bigwedge^2 \boldsymbol{H}_b)$, so the antisymmetric-times-antisymmetric subspace lies in $\boldsymbol{H}_2$ while being orthogonal to all symmetric factor states $\mathrm{symPow}\,2\,\varphi \otimes \mathrm{symPow}\,2\,\chi$.
- **Formal counterexample**: `Papers.arxiv_2303_05908.not_exists_isometry_vortexSector_two_to_symCovering` ([SectorEmbeddings.lean](Papers/arxiv_2303_05908/SectorEmbeddings.lean)) constructs an explicit nonzero vector in `VortexSector 2` orthogonal to every product state and proves that no linear isometry from `VortexSector 2` into `SymProdSector 2` extends $\mathrm{symPow}\,2\,(\varphi \otimes \chi) \mapsto \mathrm{symPow}\,2\,\varphi \otimes \mathrm{symPow}\,2\,\chi$.
- **Formal repair**:
  - `Papers.arxiv_2303_05908.vortexSectorToTensorCovering` embeds `VortexSector N` isometrically into the unsymmetrized tensor-power covering sector `TensorCoveringSector N` for all $N$.
  - `Papers.arxiv_2303_05908.symProdSectorToVortexSector` and `Papers.arxiv_2303_05908.symProdSectorToCovering` embed `SymProdSector N` isometrically into `VortexSector N` and `CoveringFockSpace`.
  - `Papers.arxiv_2303_05908.vortexSectorZeroEquivSymProd` and `Papers.arxiv_2303_05908.vortexSectorOneEquivSymProd` prove exact unitary equivalence for $N = 0$ and $N = 1$.

### 2. Upper Sector Bound for the Evolved State $|\Psi(t)\rangle$ (Section 4)

- **Location**: `Talalov_2023_revised2.tex:473` (Section 4, `arXiv:2303.05908v3`).
- **Discrepancy**: Line 471 correctly shows that for $N = 1$ decays the evolved state $|\Psi(t)\rangle = (1 - i\varepsilon V_1)|\boldsymbol{1}_f\rangle$ belongs to $\boldsymbol{H}_1 \oplus \boldsymbol{H}_2$, and Fig. 1 (`vortices.eps`) depicts $N$ binary splittings starting from $|\boldsymbol{1}_f\rangle \in \boldsymbol{H}_1$ and producing $N + 1$ vortices at time $t$. However, line 473 writes the general inclusion $|\Psi(t)\rangle \in \boldsymbol{H}_1 \oplus \dots \oplus \boldsymbol{H}_N$. Applying $\prod_{n=N}^1 (1 - i\varepsilon V_n)$ to $|\boldsymbol{1}_f\rangle \in \boldsymbol{H}_1$ produces the degree-$N$ term $(-i\varepsilon)^N V_N \cdots V_1 |\boldsymbol{1}_f\rangle \in \boldsymbol{H}_{N+1}$, which is generically nonzero whenever $\varepsilon \neq 0$ and the splitting operator $S$ is nonzero.
- **Formal counterexamples**: `Papers.arxiv_2303_05908.evolvedState_erratum_counterexample_one` and `Papers.arxiv_2303_05908.evolvedState_erratum_counterexample_two` ([BornEvolution.lean](Papers/arxiv_2303_05908/BornEvolution.lean)) construct concrete non-vacuous $N = 1$ and $N = 2$ configurations with $t > 0$, $\mathsf{t^v} > 0$, $N = \lfloor t / \mathsf{t^v} \rfloor - 1$, ordered decay schedules $0 < t_1 < \dots < t_N < t$, $f \neq 0$, and nonzero splitting operator $S$ where the $\boldsymbol{H}_{N+1}$ component of `evolvedState` is strictly nonzero.
- **Formal repair**: `Papers.arxiv_2303_05908.evolvedState_support` proves $|\Psi(t)\rangle \in \bigoplus_{k=1}^{N+1} \boldsymbol{H}_k$ for all $N \in \mathbb{N}$ (matching `evolvedState_one` for $N = 1$ and Fig. 1), and `Papers.arxiv_2303_05908.turbulentDensityMatrix_toCLM_vanishes_off_support` / `turbulentDensityMatrix_toCLM_apply_sector_eq_zero` ([DensityMatrix.lean](Papers/arxiv_2303_05908/DensityMatrix.lean)) carry this sharp $\bigoplus_{k=1}^{N+1} \boldsymbol{H}_k$ localization through to $\hat{\rho}(t)$.

### 3. Lower Product Index $k = 0$ in Eq. (30) (Section 5)

- **Location**: `Talalov_2023_revised2.tex:540` (Section 5, Eq. (30), `arXiv:2303.05908v3`).
- **Discrepancy**: On line 529, the decay probabilities $w_k(\mathsf{t^v}; t_{k-1}, t_k)$ are introduced for $k = 1, \dots, N$ with $t_0 = 0$. Eq. (30) on line 540 instead writes the product starting at $k = 0$: $\prod_{k=0}^N w_k(\mathsf{t^v}; t_{k-1}, t_k)$. Because $t_{-1} = t_0 = 0$ (or $t_0 - t_{-1} = 0$), the $k = 0$ factor evaluates to $w_0(\mathsf{t^v}; 0, 0) = \theta(0)[1 - \exp(0)] = 0$, causing the entire product weight $w(\mathsf{t^v}; t_1, \dots, t_N)$ and hence the density matrix integral Eq. (26) to vanish identically.
- **Formal counterexamples**:
  - `Papers.arxiv_2303_05908.zeroIndex_product_eq_zero` and `Papers.arxiv_2303_05908.zeroIndex_product_counterexample` ([DecaySchedule.lean](Papers/arxiv_2303_05908/DecaySchedule.lean)) prove that the literal $k = 0$ product vanishes identically even on an ordered decay schedule $0 < t_1 < t_2 < t$ with $\mathsf{t^v} > 0$, whereas the $k = 1, \dots, N$ product is strictly positive.
  - `Papers.arxiv_2303_05908.zeroIndex_densityMatrix_eq_zero` ([DensityMatrix.lean](Papers/arxiv_2303_05908/DensityMatrix.lean)) proves that inserting the literal $k = 0$ product into Eq. (26) yields $\hat{\rho}(t) = 0$ identically.
- **Formal repair**: `Papers.arxiv_2303_05908.scenarioDecayWeight` ([DecaySchedule.lean](Papers/arxiv_2303_05908/DecaySchedule.lean)) indexes the product over $k = 1, \dots, N$ as specified on line 529, satisfying `scenarioDecayWeight_pos_iff` on $(0, t_1, \dots, t_N)$ and yielding strictly positive-trace density matrices (`traceClassTraceCLM_turbulentDensityMatrix_pos`, `isDensityState_normalizedTurbulentDensityMatrix`, and `canonicalTurbulentDensityMatrix_nondegenerate_witness` in [DensityMatrix.lean](Papers/arxiv_2303_05908/DensityMatrix.lean)).

## Verification

- Built and checked with Lean 4 (`v4.36.0`): `lake build`, `lake exe runLinter --no-build`, `lake exe module-system Papers.arxiv_2303_05908`, and `lake exe axioms --module Papers.arxiv_2303_05908`.
