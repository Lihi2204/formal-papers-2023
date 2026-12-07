# Classifying Fermionic States via Many-Body Correlation Measures

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of the mathematical definitions, constructions, examples, asymptotics,
and main theorems of *Classifying fermionic states via many-body correlation measures*
(`arXiv:2309.07956v3`).

## Source & Attribution

- **Title**: *Classifying fermionic states via many-body correlation measures*
- **Author(s)**: Mykola Semenyakin, Yevheniia Cheipesh, Yaroslav Herasymenko
- **Copyright**: Copyright © 2023 Mykola Semenyakin, Yevheniia Cheipesh, Yaroslav Herasymenko (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2309.07956 (`arXiv:2309.07956v3`); DOI: https://doi.org/10.22331/q-2025-04-15-1705; Quantum 9, 1705 (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All results are formalized in `Papers/arxiv_2309_07956/` inside `namespace Papers.arxiv_2309_07956`
and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero
`sorry`s and zero custom axioms:

- **Mathematical coverage**: All definitions, propositions, lemmas, and main theorems in the main
  text (`arxiv_v3.tex`, Eqs. (1)–(21)) and Appendices A–B and D–I (Eqs. (22)–(31), (35)–(100))—including the Plücker operator
  $\Omega$, twisted purities $\omega_k$, correlated classes $\mathcal{G}_k$, single-particle
  unitary invariance and $\mathcal{G}_1$ Slater determinant characterization, Hamming-diameter/CI
  and Dyson-perturbation characterizations, Cauchy–Schwarz bound $\omega_k \le \binom{n}{k}
  \binom{l-n}{k}$, subsystem generating-function multiplicativity and Bell-like product states,
  $O(d)$/$SO(d)$-invariant Haar sphere purities and thermodynamic/Gaussian/dilute limits, and
  Theorems 1–3 (recursive Wick rule, cumulant amplitude decomposition, and bidirectional
  `Ansatz ⇔ Generalized Wick` polynomial-parameter non-Slater representation plus Fig. 1(c)
  strict `⇒` separation witness)—are proved formally.
- **Appendix C numerical models and Figure 2**: `Hamiltonians.lean` formalizes the exact 1D
  periodic spinful Hubbard Hamiltonian (`hubbardHamiltonian`) and 4-fermion complex SYK
  Hamiltonian (`sykHamiltonian`) of Appendix C (Eqs. (32)–(34)), proving Hermiticity, particle-number conservation,
  and sector preservation. The exact-diagonalization numerical plots in Figure 2 (`plot_plucker.pdf`)
  and Appendix C are empirical simulations rather than mathematical theorems and are not formalized
  as theorems; the analytical comparison curves in Figure 2 (the universal upper bound, Bell-like
  product state generating function, and Haar-averaged twisted purity) are formalized in full.
- **Open even–odd equivalence question (Footnote 7)**: Figure 2's caption and Footnote 7
  (`ftnt_oddeven`) note empirically from symbolic computation that $\Omega^k \ket{v} \otimes
  \ket{v} = 0$ appears equivalent for $k = 2r - 1$ and $k = 2r$, leaving an analytic proof open.
  This conjecture is left unasserted.
- **Reference-state assumptions in Theorems 1–3**: Following Appendices G–I ($G = (1, \dots, n)$
  with $v(G) \neq 0$), Theorems 1–3 are proved both for any ordered reference occupation set $G$
  satisfying $G < [l] \setminus G$ and $v(G) \neq 0$ and specialized to `initialModes l n`;
  `wick_recursion_fails_without_order` verifies that the ordering condition $G < Q$ is sharp for
  the unpermuted recursive identity.
- **Compiled-source statement discrepancies**: Five formula discrepancies in `arXiv:2309.07956v3`
  are documented alongside compiling counterexamples and repaired theorems in
  [Formalization Notes](#formalization-notes).

## Module Map

| Module | Paper Section / Appendix | Key Contents |
| :--- | :--- | :--- |
| [`ShuffleSigns.lean`](Papers/arxiv_2309_07956/ShuffleSigns.lean) | Appendix A (Eqs. (23)–(26)) | `orderedSeqEquivFinset`, `shuffleSign`, `listShuffleSign`, `partitionSign` |
| [`FermionicFock.lean`](Papers/arxiv_2309_07956/FermionicFock.lean) | Notations & Appendix A (Eqs. (22), (27)–(29)) | `FockSpace`, CARs, `createMonomial`/`annihMonomial`, canonical bridges to `EuclideanSpace`, `ExteriorAlgebra`, and `⋀[ℂ]^n` |
| [`Hamiltonians.lean`](Papers/arxiv_2309_07956/Hamiltonians.lean) | Main text (Eqs. (13)–(14), Dyson) & Appendix C (Eqs. (32)–(34)) | `fourFermionInteraction`, `hubbardHamiltonian`, `sykHamiltonian`, `HasHammingRadius`, Dyson truncation bounds |
| [`TwistedPurity.lean`](Papers/arxiv_2309_07956/TwistedPurity.lean) | Eqs. (2)–(11), (17) & Appendix B (Eqs. (30)–(31)) | `pluckerOp`, `InCorrelatedClass`, `twistedPurity`, `rdm`, `twistedRdm`, $\omega_1 = \mathrm{Tr}(\rho_1 - \rho_1^2)$, $(4,2)$ Plücker, Appendix B expansion + erratum |
| [`SingleParticleInvariance.lean`](Papers/arxiv_2309_07956/SingleParticleInvariance.lean) | Eqs. (1)–(8) | `singleParticleLift`, `fockExpQuadratic`, $[\Omega, U \otimes U] = 0$, complete $\mathcal{G}_1$ Slater characterization |
| [`CorrelatedClasses.lean`](Papers/arxiv_2309_07956/CorrelatedClasses.lean) | Eqs. (12)–(15), $(8,4)$ & Appendix F (Eqs. (61)–(66)) | `HasBoundedHammingDiameter`, `ciSubspace` + even-$k$ erratum, `posSemidef_rdm`/`twistedRdm`, $\omega_k \le \binom{n}{k}\binom{l-n}{k}$, `eightFourBell`/`eightFourGHZ` |
| [`ProductStatesAndBell.lean`](Papers/arxiv_2309_07956/ProductStatesAndBell.lean) | Appendix D (Eqs. (35)–(39)) | `fockWedge`, `purityGenFunc`, $\exp(\beta \Omega)$ multiplicativity, `bellLikeState`, `not_inCorrelatedClass_bellLikeState_pow` |
| [`SubsystemThermodynamics.lean`](Papers/arxiv_2309_07956/SubsystemThermodynamics.lean) | Appendix D (L616 & Eqs. (40)–(44)) | Stirling Gaussian limit, `multiConv_gaussianWeight`, complex-root log-derivatives (`totalMean`, `totalInvCurv`), `bellFactorRoots`, $k = 0$ erratum |
| [`HaarPurity.lean`](Papers/arxiv_2309_07956/HaarPurity.lean) | Appendix E (Eqs. (45)–(52)) | `TauCeti.Probability.uniformSphereMeasure`, $O(d)$/$SO(d)$ Haar bridges, `four_point_haar_moment`, contractions, $\langle \omega_k \rangle$ + $(-1)^k$ erratum |
| [`HaarAsymptotics.lean`](Papers/arxiv_2309_07956/HaarAsymptotics.lean) | Appendix E (Eqs. (53)–(58)) | `binaryNegEntropy`, Stirling suppression, `haarPurityRate`, saddle point $\varkappa_*$, log-rate & Gaussian limits |
| [`HaarDiluteAsymptotics.lean`](Papers/arxiv_2309_07956/HaarDiluteAsymptotics.lean) | Appendix E (Eqs. (59)–(60)) | `tendsto_haarAvgTwistedPurity_div_dilute`, Poisson scaling $\langle \omega_k \rangle \sim \langle \omega_1 \rangle^k / k!$, truncated generating polynomial |
| [`WickRecursion.lean`](Papers/arxiv_2309_07956/WickRecursion.lean) | Eqs. (16)–(18) & Appendix G (Eqs. (67)–(73), `thm:gen_wick_iter`) | `initialModes`, Theorem 1 `wick_recursion`, Slater determinant rule `slater_wick_det`, `connectedAmplitude`, `wick_recursion_fails_without_order` |
| [`GeneratingFunctionSeries.lean`](Papers/arxiv_2309_07956/GeneratingFunctionSeries.lean) | Appendices H–I (Eqs. (77), (80), (85), (92)–(94)) | Multi-index vectors, `wickCoeffNu` + inverted-binomial erratum, `wickTaylorCoeff`, Cauchy-product PDE |
| [`GeneratingFunctionODE.lean`](Papers/arxiv_2309_07956/GeneratingFunctionODE.lean) | Eq. (21) & Appendix I (Eqs. (83), (95)–(100)) | `ansatzFunc`, `ansatzScaledFunc`, local/global reflection ODE, `iteratedDeriv_ansatzFunc_scaled_zero` |
| [`WickCumulantExpansion.lean`](Papers/arxiv_2309_07956/WickCumulantExpansion.lean) | Appendix H (Eqs. (74)–(80), `thm:thm_corr_decomposition`) | `pairPartitions`, `boundedPairPartitions`, `partitionMultiplicity`, Theorem 2 `wick_cumulant_decomposition` |
| [`ExcitationGenerators.lean`](Papers/arxiv_2309_07956/ExcitationGenerators.lean) | Eq. (20) & Appendix I (Eqs. (82), (84), (86)) | `pairExcitationOp`, `excitationGenerator`, `canonicalAnsatzParams`, `boundedSubPartitions`, `subPartitionOp`, nilpotency |
| [`NonSlaterAnsatz.lean`](Papers/arxiv_2309_07956/NonSlaterAnsatz.lean) | Fig. 1(c)–(d), Eqs. (19)–(21) & Appendix I (Eqs. (81)–(91)) | `evalAnsatzFuncOnGenerators`, Theorem 3 `non_slater_ansatz` + `non_slater_ansatz_converse`, `non_slater_ansatz_iff_generalized_wick`, `card_ansatzParamPairs_le`, `fourTwoBellWitness` |

## Canonical Representations

- **Fermionic Fock space**: `FockSpace l := Finset (Fin l) → ℂ`, bridged via linear
  isometries/equivalences to `EuclideanSpace ℂ (Finset (Fin l))` (`fockEquivEuclideanSpace`),
  `ExteriorAlgebra ℂ (EuclideanSpace ℂ (Fin l))` (`fockEquivExteriorAlgebra`), and
  `⋀[ℂ]^n (EuclideanSpace ℂ (Fin l))` (`nParticleSubspaceEquivExteriorPower`).
- **Single-particle unitaries and Haar sphere**: `Matrix.unitaryGroup (Fin l) ℂ` and the
  normalized $O(d)$/$SO(d)$-invariant spherical probability measure
  `TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (NParticleIndex l n))` on
  `Metric.sphere (0 : EuclideanSpace ℝ (NParticleIndex l n)) 1` (invariant under `⊤` and
  `Convex.specialOrthogonalSubgroup` via `Convex.isGroupInvariantMeasure_uniformSphereMeasure`,
  and coinciding with the Haar orbit pushforwards via
  `Convex.map_orthogonalHaarMeasure_toHomeomorphSphere` and, for $d \ge 2$,
  `Convex.map_specialOrthogonalHaarMeasure_toHomeomorphSphere`).

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2309_07956'
lake exe axioms --module 'Papers.arxiv_2309_07956'
```

## Formalization Notes

All discrepancies below refer strictly to the compiled TeX source
`arxiv_v3.tex` of `arXiv:2309.07956v3` (*Classifying fermionic
states via many-body correlation measures*, Quantum 9, 1705 (2025)). Every item is verified by a
compiling Lean 4 counterexample on canonical carriers satisfying all standing paper assumptions
and a proved repaired formulation under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

---

### 1. Configuration-Interaction Subspace Dimension Upper Limit (Eq. (15))

- **Source location**: Main text, Eq. (15) (`\label{eq:dimension_counting}`, `arxiv_v3.tex` lines
  230–239).
- **Statement discrepancy**: Under the strict Hamming-radius condition $|S \triangle S_0| < k$
  of Eq. (14) (`\label{eq:slater_radius}`, `arxiv_v3.tex` lines 225–228), any $n$-particle basis
  state $\ket{S}$ has symmetric difference cardinality $|S \triangle S_0| = 2 |S \setminus S_0| =
  2 r$. Consequently $2 r < k$ is equivalent to $r \le \lfloor (k - 1) / 2 \rfloor$, whereas
  Eq. (15) writes the upper sum limit as $\lfloor k / 2 \rfloor$. For odd $k$ the two limits agree,
  whereas for even $k \ge 2$ with $n \ge k/2$ and $l - n \ge k/2$ the $r = k/2$ shell satisfies
  $|S \triangle S_0| = k \not< k$ and is excluded from the subspace.
- **Lean repair and counterexample**:
  - Repaired dimension formula: `finrank_ciSubspace` and odd-$k$ agreement
    `finrank_ciSubspace_eq_printed_of_odd` in [`CorrelatedClasses.lean`](Papers/arxiv_2309_07956/CorrelatedClasses.lean).
  - Counterexample: `finrank_ciSubspace_two_one_two` and `finrank_ciSubspace_ne_printed_even` in
    [`CorrelatedClasses.lean`](Papers/arxiv_2309_07956/CorrelatedClasses.lean) for $(l, n, k) = (2, 1, 2)$ and $S_0 =
    \{0\}$, where the true CI subspace dimension is `1` while the printed sum up to $\lfloor 2/2
    \rfloor = 1$ evaluates to `2`.

---

### 2. Twisted $k$-RDM Contraction Sign (Appendix B, Eqs. (30)–(31))

- **Source location**: Appendix B (`\label{app:twisted_RDM}`, Eqs. (30)–(31), `arxiv_v3.tex` lines
  553–560).
- **Statement discrepancy**: In expanding $\tilde{\rho}_k^{Q, P} = \bra{v} \Psi_Q \Psi^\dagger_P
  \ket{v}$ into lower-order RDMs for $|P| = |Q| = k$, line 554 places a sign $(-1)^{|P'|}$ on
  the contraction $\Psi_{Q'} \Psi^\dagger_{P'} \mapsto \delta_{Q' P'}$, yielding overall phase
  $(-1)^{|P'| + |\bar{P}'|} = (-1)^{|P|}$ in lines 554–559. However, since $\Psi_{Q'} =
  \psi_{i_1} \cdots \psi_{i_m}$ and $\Psi^\dagger_{P'} = \psi^\dagger_{i_m} \cdots
  \psi^\dagger_{i_1}$ contract innermost pairs first via $\psi_{i_m}\psi^\dagger_{i_m} =
  1 - \psi^\dagger_{i_m}\psi_{i_m}$, the full contraction carries sign $+1$; only commuting the
  uncontracted operators $\Psi_{\bar{Q}'}$ and $\Psi^\dagger_{\bar{P}'}$ produces the sign
  $(-1)^{|\bar{Q}'||\bar{P}'|} = (-1)^{|\bar{P}'|} = (-1)^{|P \setminus S|}$ (with $S = P' = Q'$).
- **Lean repair and counterexamples**:
  - Repaired identities: `annihMonomial_comp_createMonomial_eq_sum_of_card_eq` and
    `twistedRdm_eq_sum_rdm` in [`TwistedPurity.lean`](Papers/arxiv_2309_07956/TwistedPurity.lean).
  - Counterexamples: `twistedRdmPrinted_ne_twistedRdm_k1` at $(l, n, k) = (2, 1, 1)$ with $v =
    \ket{\{1\}}$ and $P = Q = \{0\}$ (where $\tilde{\rho}_1^{P, P} = 1$ while `twistedRdmPrinted`
    gives $-1$) and `twistedRdmPrinted_ne_twistedRdm_k2` at $(l, n, k) = (3, 1, 2)$ with $v =
    \ket{\{0\}}$ and $P = Q = \{0, 1\}$ (where $\tilde{\rho}_2^{P, P} = 0$ while
    `twistedRdmPrinted` gives $2$), both in [`TwistedPurity.lean`](Papers/arxiv_2309_07956/TwistedPurity.lean).

---

### 3. Subsystem Generating Polynomial and Log-Derivative Lower Index (Appendix D, line 616 and Eq. (44))

- **Source location**: Appendix D (`\label{app:bell_therm_purity}`, inline definition of
  $Z_0(\beta^2)$ at line 616 before Eq. (40), and Eq. (44) at lines 632–636 of `arxiv_v3.tex`).
- **Statement discrepancy**: Because $Z_0(0) = 1$, the constant term $\omega_{0,0} = 1$ must be
  included in $Z_0(\beta^2) = \sum_{k=0}^r \beta^{2k} \omega_{0,k}$ and in all three
  logarithmic-derivative identities at $\beta = 1$ (Eq. (44)), whereas lines 616 and 633–635
  print the lower summation index as $k = 1$.
- **Lean repair and counterexamples**:
  - Repaired identities: `subsystemLogDeriv_pow_rate`, `subsystemLogDeriv_exp_rate`,
    `subsystemLogDeriv_mean`, and `subsystemLogDeriv_invCurv` (plus direct complex-root
    instantiation on `bellLikeState` via `bellFactorRoots`) in
    [`SubsystemThermodynamics.lean`](Papers/arxiv_2309_07956/SubsystemThermodynamics.lean).
  - Counterexamples: `subsystemLogDerivPrinted_ne_factor` ($d = 2, l = 2, r = 1, p_1 = 1$, where
    all three $k = 1$ formulas fail) and `subsystemLogDerivPrinted_ne_bellLikeState` (on the
    4-mode Bell-like state $\ket{\varphi}$, where $Z(\ket{\varphi}, 1) = 3 \neq 2$, the printed
    mean $3/8$ disagrees with `totalMean 4 bellFactorRoots = 1/4`, and the printed inverse
    curvature $1/8$ disagrees with `totalInvCurv 4 bellFactorRoots = 1/3`), both in
    [`SubsystemThermodynamics.lean`](Papers/arxiv_2309_07956/SubsystemThermodynamics.lean).

---

### 4. Fermionic Exchange Sign $(-1)^k$ in Haar-Averaged Twisted Purity (Appendix E, Eqs. (50) and (52))

- **Source location**: Appendix E (`\label{app:Haar_purity}`, Eq. (50) at lines 662–664 and Eq.
  (52) `\label{eq:Haar}` at lines 669–672 of `arxiv_v3.tex`; note also that Eq. (49) at lines
  659–661 transposes the displayed summation bounds in print).
- **Statement discrepancy**: In the second $O(d)$-contraction term $\sum_{|I|=|J|=k}
  \sum_{|A|=|B|=n} \bra{A}\Psi_I\Psi^\dagger_J\ket{B}\bra{B}\Psi^\dagger_I\Psi_J\ket{A}$,
  expressing $A = S \cup J$ and $B = S \cup I$ yields the fermionic sign product $\sigma(I, J)
  \sigma(J, I) = (-1)^{k^2} = (-1)^k$. Both Eq. (50) and the binomial and factorial forms of
  Eq. (52) omit this $(-1)^k$ factor on the second term. For even $k$ the printed and true
  formulas coincide (`haarAvgTwistedPurity_eq_printed_of_even`), whereas for odd $k$ they differ.
- **Lean repair and counterexamples**:
  - Repaired formulas: `haarContractionTerm2_summand`, `haarContractionTerm2_eq`,
    `haarAvgTwistedPurity_eq_paper_binomial`, and `haarAvgTwistedPurity_eq_paper_factorial` in
    [`HaarPurity.lean`](Papers/arxiv_2309_07956/HaarPurity.lean).
  - Counterexamples: `haarAvgTwistedPurityPrinted_four_two_one` at $(l, n, k) = (4, 2, 1)$
    (where `haarAvgTwistedPurity 4 2 1 = 1/4`, obeying the deterministic upper bound $\omega_1 \le
    1$ on $S^5$, while `haarAvgTwistedPurityPrinted 4 2 1 = 5/4 > 1$) and
    `haarAvgTwistedPurity_six_three_three` at $(l, n, k) = (6, 3, 3)$ (where $\omega_3(\ket{u}) = 0$
    identically on $S^{19}$ so $\langle \omega_3 \rangle = 0$, whereas
    `haarAvgTwistedPurityPrinted 6 3 3 = 1/11`), both in [`HaarPurity.lean`](Papers/arxiv_2309_07956/HaarPurity.lean).

---

### 5. Inverted Binomial Coefficients in the $\nu(\mathbf{m})$ Recursion (Appendix H Eqs. (77), (80) and Appendix I Eq. (92))

- **Source location**: Appendix H Theorem 2 (`\label{thm:thm_corr_decomposition}`, Eq. (77)
  `\label{eq:nu_def}`, `arxiv_v3.tex` lines 849–854, and its proof step Eq. (80), lines 881–889)
  and Appendix I (Eq. (92) `\label{eq:nu_def_copy}`, `arxiv_v3.tex` lines 979–984).
- **Statement discrepancy**: For $\mathbf{m}' < \mathbf{m}$, the printed recursions display
  $\prod_{i=1}^k \binom{m'_i}{m_i}$ instead of $\prod_{i=1}^k \binom{m_i}{m'_i}$ (while Eq. (93),
  line 987 in the proof of Theorem 3 implicitly uses the corrected $\binom{m_i}{m'_i}$ factorial
  ratio). Because $\mathbf{m}' < \mathbf{m}$ forces $m'_i < m_i$ in at least one coordinate $i$,
  the printed binomial product vanishes identically on every summand whenever $|\mathbf{m}| > 1$,
  collapsing the recursion to zero.
- **Lean repair and counterexample**:
  - Repaired definition and proof: `multiplicityBinom` and `wickCoeffNu` in
    [`GeneratingFunctionSeries.lean`](Papers/arxiv_2309_07956/GeneratingFunctionSeries.lean), used to prove Theorems 2
    and 3 in [`WickCumulantExpansion.lean`](Papers/arxiv_2309_07956/WickCumulantExpansion.lean),
    [`ExcitationGenerators.lean`](Papers/arxiv_2309_07956/ExcitationGenerators.lean), and
    [`NonSlaterAnsatz.lean`](Papers/arxiv_2309_07956/NonSlaterAnsatz.lean).
  - Counterexample: `wickCoeffNuPrinted_eq_zero_of_one_lt_norm` and
    `wickCoeffNuPrinted_ne_wickCoeffNu_fin_one_two` in
    [`GeneratingFunctionSeries.lean`](Papers/arxiv_2309_07956/GeneratingFunctionSeries.lean), showing that
    `wickCoeffNuPrinted` evaluates to `0` at $k = 1, m_1 = 2$ whereas the true coefficient is `1`.
