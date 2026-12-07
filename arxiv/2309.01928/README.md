# Questionable and Unquestionable in Quantum Mechanics (`arXiv:2309.01928v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of László E. Szabó, Márton Gömöri, and Zalán Gyenis, *Questionable and
Unquestionable in Quantum Mechanics* (`arXiv:2309.01928v3`), proved entirely under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2309_01928`.

## Formalization Notes

All citations below refer to the compiled LaTeX source
`Questionable_and_Unquestionable_in_QM-preprint-v2.tex` of László E. Szabó, Márton Gömöri, and
Zalán Gyenis, *Questionable and Unquestionable in Quantum Mechanics* (`arXiv:2309.01928v3`, prior
to `\end{document}`).

---

### 1. Section 3.1, Lemma 4: Non-Binary Extreme Points of $\varphi(M, S)$ When $\mathfrak{P} \ne \emptyset$

- **Source location**: Section 3.1, Lemma 4 (`\label{The-vertices-of-fi}`, lines 838–1070 of
  `arXiv:2309.01928v3`).
- **Note**: Lemma 4 states that the vertices (extreme points) of the state polytope
  $\varphi(M, S)$ are precisely the $\{0, 1\}$-valued vectors $\vec{f} \in \varphi(M, S)$
  satisfying properties (a)–(e). While every binary vector in $\varphi(M, S)$ is indeed an extreme
  point (`OperationalSetup.mem_extremePoints_phiPolytope_of_mem_binaryVertices`), the converse fails
  in general whenever the set $\mathfrak{P}$ of simultaneously possible multi-measurement subsets
  is nonempty. In the proof (lines 1041–1049), the coefficients
  ${}_i^r \kappa_s, {}_i^r \kappa'_{s_1 \dots s_{L'}}, {}_i^r \lambda$ in equation
  `\label{eq:dekompozicio}` depend implicitly on the chosen values of $\tau_i^r$ and
  $\tau_{i_1 \dots i_L}^{r_1 \dots r_L}$, so the off-diagonal entries of the matrix $\beta$ cannot be
  held fixed while varying the diagonal $\tau$ parameters independently to guarantee
  $\det \beta \ne 0$.
- **Formal counterexample (`Papers/arxiv_2309_01928/CoinModels.lean`)**:
  Consider the two-measurement, two-outcome operational setup `twoMeasTwoOutcomeSetup`
  ($N = 2$, $m_1 = m_2 = 2$, $\mathfrak{I} = \emptyset$, so $\mathfrak{P} = \{\{0, 1\}\}$) and the
  vector `fractionalPhiVertex` assigning $1/2$ to all four single-outcome coordinates
  $x_{0,0}, x_{0,1}, x_{1,0}, x_{1,1}$, $1/2$ to $\{x_{0,0}, x_{1,0}\}$ and $\{x_{0,0}, x_{1,1}\}$,
  and $0$ to $\{x_{0,1}, x_{1,0}\}$ and $\{x_{0,1}, x_{1,1}\}$. The formalization proves:
  - `fractionalPhiVertex_mem_phiPolytope` (`fractionalPhiVertex ∈ twoMeasTwoOutcomeSetup.phiPolytope`),
  - `fractionalPhiVertex_mem_extremePoints_phiPolytope`
    (`fractionalPhiVertex ∈ twoMeasTwoOutcomeSetup.phiPolytope.extremePoints ℝ`), and
  - `fractionalPhiVertex_not_isBinaryVec`
    (`¬ twoMeasTwoOutcomeSetup.IsBinaryVec fractionalPhiVertex`).
- **Sharp amended statement (`Papers/arxiv_2309_01928/StatePolytope.lean`)**:
  Defining the binary-vertex convex hull $\nu^*(M, S) := \mathrm{conv}(\mathrm{binaryVertices}(S))$
  (`OperationalSetup.vertexHullPolytope`), the characterization holds for all operational setups on
  $\nu^*(M, S)$ without requiring $\mathfrak{P} = \emptyset$
  (`OperationalSetup.extremePoints_vertexHullPolytope_eq_binaryVertices`), and holds for all of
  $\varphi(M, S)$ whenever $\mathfrak{P} = \emptyset$
  (`OperationalSetup.phiPolytope_eq_vertexHullPolytope_of_possibleMeas_empty` and
  `OperationalSetup.extremePoints_phiPolytope_eq_binaryVertices_of_possibleMeas_empty`).

---

### 2. Section 6, Theorem 9: Quantum Representation Scope When $\mathfrak{P} \ne \emptyset$

- **Source location**: Section 6, Theorem 9 (`\label{Theorem:Main}`, lines 1743–1825 of
  `arXiv:2309.01928v3`).
- **Note**: Theorem 9 asserts that for every operational setup there exist a Hilbert space
  $H$ and closed outcome subspaces $E_i^r \subseteq H$ satisfying orthogonality ($E_i^r \perp E_j^r$
  for $i \ne j$) and completeness ($\bigvee_{k=1}^{n_r} E_k^r = H$) such that *every* state
  $\vec{Z} \in \varphi(M, S)$ is arbitrarily well approximated by pure-state trace probabilities.
  Step I of the proof (lines 1767–1807) invokes Lemma 4 to decompose every
  $\vec{Z} \in \varphi(M, S)$ as a convex combination of binary vertices satisfying property (d).
  When $\mathfrak{P} \ne \emptyset$, `fractionalPhiVertex ∈ twoMeasTwoOutcomeSetup.phiPolytope`
  satisfies $Z_{0,0} = 1/2$ together with $Z_{\{x_{0,0}, x_{1,0}\}} = 1/2$ and
  $Z_{\{x_{0,0}, x_{1,1}\}} = 1/2$. Yet in *any* real or complex Hilbert space $H$ (finite- or
  infinite-dimensional), for any vector $\Psi \in H$ and any closed subspaces
  $E_{0,0}, E_{1,0}, E_{1,1} \subseteq H$ with $E_{1,0} \perp E_{1,1}$, the orthogonal decomposition
  theorem yields the marginal inequality (`errata_hilbert_marginal_bound` in `PitowskyApprox.lean`):
  $$\|P_{E_{0,0} \wedge E_{1,0}} \Psi\|^2 + \|P_{E_{0,0} \wedge E_{1,1}} \Psi\|^2 \le \|P_{E_{0,0}} \Psi\|^2,$$
  which prevents approximating $(1/2, 1/2, 1/2)$ within any tolerance $\varepsilon \le 1/6$. (This
  also affects the remark in **(D2)** asserting that no Cirel'son-type restrictions arise on
  $\varphi(M, S)$ beyond **(E1)**–**(E3)** when $\mathfrak{P} \ne \emptyset$; note that on the
  binary-vertex hull $\nu^*(M, S) = c(M, S)$, classical correlations hold and Theorem 9 holds
  without Cirel'son bounds. The same $\nu^*(M, S) \subsetneq \varphi(M, S)$ boundary when
  $\mathfrak{P} \ne \emptyset$ governs downstream constructions built on
  $D(\Lambda) = \nu^*(M, S)$, namely `maxEntropySection` and `liftedOneParamGroup` in
  `MaxEntropyDynamics.lean`, `orthantManifold` and `orthantOneParamGroup` in `OrthantDynamics.lean`,
  and **(D5)** in `EventDeviations.lean`.)
- **Formal counterexample (`Papers/arxiv_2309_01928/QuantumRepresentation.lean`)**:
  - `errata_theorem_main_fractionalPhiVertex_not_approx` (over arbitrary real or complex Hilbert
    spaces `[RCLike 𝕜]`),
  - `errata_theorem_main_not_exists_hilbert_rep` (nonexistence of any $\varepsilon$-approximating
    orthogonal subspace representation of `twoMeasTwoOutcomeSetup.phiPolytope` for
    $\varepsilon \le 1/6$), and
  - `errata_theorem_main_euclidean_not_approx` (finite-dimensional Euclidean trace specialization).
- **Sharp amended statements (`Papers/arxiv_2309_01928/QuantumRepresentation.lean`)**:
  The exact and $\varepsilon$-approximate quantum representations (as well as Theorems 10 and 11 and
  the functional-relabeling corollary) hold for all operational setups on $\nu^*(M, S)$ without
  requiring $\mathfrak{P} = \emptyset$
  (`OperationalSetup.exists_unitVec_quantumTrace_eq_of_mem_vertexHullPolytope`,
  `OperationalSetup.exists_unitVec_quantumTrace_approx_of_mem_vertexHullPolytope`,
  `OperationalSetup.quantumRepresentation_vertexHullPolytope`), and therefore for all of
  $\varphi(M, S)$ whenever $\mathfrak{P} = \emptyset$
  (`OperationalSetup.exists_unitVec_quantumTrace_eq_of_mem_phiPolytope_of_possibleMeas_empty`).

## Source & Attribution

- **Title**: *Questionable and Unquestionable in Quantum Mechanics*
- **Author(s)**: Laszlo E. Szabo, Marton Gomori, Zalan Gyenis
- **Copyright**: Copyright © 2023 Laszlo E. Szabo, Marton Gomori, Zalan Gyenis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2309.01928 (`arXiv:2309.01928v3`); arXiv quant-ph (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Truthful Statement Summary

All formalized theorems, lemmas, and corollaries are proved **under standard Lean axioms** without
any `sorry`s or custom axioms:

- **Sections 2–5, Appendices 1–3**: Operational setups (`OperationalSetup`), event algebras
  $\mathcal{A}$ and $\mathcal{A}'$, empirical conditions **(E1)**–**(E4)**, Theorem 1 (unique
  probability determination), Lemmas 2–3, Theorem 12 (H-polytope vertex criterion backed by
  `TauCeti.polyhedron`), Lemma 4 on the binary-vertex hull $\nu^*(M, S)$ (and on all of
  $\varphi(M, S)$ when $\mathfrak{P} = \emptyset$), continuous and discrete biased-coin models,
  vertex bundle $D : \Lambda \to \nu^*(M, S)$ and fiber continuity, Shannon maximum-entropy section
  $\sigma$, Moving Disk dynamics $F_t$ and $T_t$, ontological screening-off and classical correlation
  polytope $c(M, S)$, and Meyer–Kay affine/linear extension (Appendix 3).
- **Section 6 (Quantum Representation, Theorems 9–11)**: Pitowsky $\varepsilon$-approximation on
  $l(M, S)$ (Lemma 8), exact and $\varepsilon$-approximate Hilbert-space trace representations and
  spectral decomposition on $\nu^*(M, S)$ (Theorems 9–11 and functional relabeling), and on all of
  $\varphi(M, S)$ whenever $\mathfrak{P} = \emptyset$.
- **Sections 7–8 (Orthant Dynamics and Deviations (D1)–(D8))**: Coordinate homeomorphism
  $O : \Lambda \to \mathcal{O}$ on `EuclideanSpace ℝ ChoiceIdx`, orthant manifold
  $\mathcal{O}_\sigma$, orthant group $G_t$, and formal proofs of every quantum-folklore deviation
  **(D1)**–**(D8)**.
- **Formalization notes Boundaries**: When $\mathfrak{P} \ne \emptyset$, $\varphi(M, S)$ can contain
  non-binary extreme points (`fractionalPhiVertex`), and unrestricted Hilbert approximation over all
  of $\varphi(M, S)$ fails (`errata_theorem_main_fractionalPhiVertex_not_approx`). See
  `## Formalization Notes` for the exact boundaries and amended statements on $\nu^*(M, S)$.

## Module Map

| Module | Paper Section | Key Declarations |
|:--- |:--- |:--- |
| `Defs.lean` | Sections 2, 3, 3.1, 4, 5 | `OperationalSetup`, `Atom`, `ExtendedAtom`, `RelFreqFunc`, `SatisfiesE1`, `SatisfiesE2`, `lPolytope`, `phiPolytope`, `binaryVertices`, `vertexHullPolytope`, `OutcomeLabeling`, `OneParamGroup` |
| `OperationalSchema.lean` | Sections 2–3 (Thm 1, Lemmas 2–3) | `one_add_totalOutcomes_add_card_maxConjSet`, `relFreqFunc_unique_of_state_and_measFreq`, `IsPossibleState`, `mem_phiPolytope_of_isPossibleState`, `isPossibleState_convexCombo`, `convex_isPossibleState`, `binaryVertexOfChoice_mem_isPossibleState` |
| `Ontology.lean` | Section 5 (Cases 2–3) | `noCrossInfluence_iff_screeningOff`, `prob_hiddenEvent_eq_condProb`, `prob_conjHiddenEvent_eq_condProb`, `stateOfFreq_mem_classicalCorrPolytope_of_elementOfReality` |
| `HPolytope.lean` | Appendix 1 (Thm 12) & Sec 3.1 | `hPolytope`, `activeIndexSet`, `hPolytope_eq_polyhedron`, `mem_extremePoints_hPolytope_iff_span_activeIndexSet_eq_top`, `isConvexPolyhedron_phiPolytope` |
| `StatePolytope.lean` | Section 3.1 (Lemma 4) | `binaryVertices_eq_range_binaryVertexOfChoice`, `extremePoints_vertexHullPolytope_eq_binaryVertices`, `phiPolytope_eq_vertexHullPolytope_of_possibleMeas_empty`, `extremePoints_phiPolytope_eq_binaryVertices_of_possibleMeas_empty`, `vertexHullPolytope_subset_isPossibleState`, `isPossibleState_eq_phiPolytope_of_possibleMeas_empty` |
| `CoinModels.lean` | Section 3.1, Fig 1, App 2 & 3 | `twoMeasTwoOutcomeSetup`, `fractionalPhiVertex`, `fractionalPhiVertex_mem_extremePoints_phiPolytope`, `biasedCoinSetup`, `continuousCoinStates`, `discreteCoinStates`, `not_convex_discreteCoinStates`, `not_convex_twoPointComposedStates`, `zero_not_mem_phiPolytope` |
| `FiberBundle.lean` | Section 3.2 (Lemmas 5–6) | `probSimplex`, `vertexProj`, `vertexFiber`, `isConvexPolyhedron_vertexFiber`, `upperHemicontinuous_vertexFiber`, `lowerHemicontinuous_vertexFiber`, `tendsto_vertexFiber_infDist_left`, `tendsto_vertexFiber_infDist_right` |
| `MaxEntropyDynamics.lean` | Sections 3.2 (Lemma 7) & 4 | `shannonEntropy`, `strictConcaveOn_shannonEntropy`, `maxEntropySection`, `continuousOn_maxEntropySection`, `liftedOneParamGroup`, `movingDiskOneParamGroup`, `movingDiskCoinOneParamGroup`, `movingDiskStateFlow_not_preserve_convexCombo`, `oscillatingCoin_not_oneParamGroup` |
| `PitowskyApprox.lean` | Section 6 (Lemma 8 & Formalization note Bound) | `pureStateOp`, `quantumTrace`, `subspaceProjOp`, `errata_hilbert_marginal_bound`, `exists_hilbert_approx_of_mem_lPolytope` |
| `QuantumRepresentation.lean` | Section 6 (Theorems 9–11) | `outcomeSubspace`, `exists_unitVec_quantumTrace_eq_of_mem_vertexHullPolytope`, `quantumRepresentation_vertexHullPolytope`, `exists_unitVec_quantumTrace_eq_of_mem_phiPolytope_of_possibleMeas_empty`, `expectedVal_eq_quantumTrace_observableOp`, `eigenspace_observableOp_eq_outcomeSubspace`, `errata_theorem_main_fractionalPhiVertex_not_approx` |
| `OrthantDynamics.lean` | Section 7 | `positiveUnitOrthant`, `orthantMap`, `orthantMapInv`, `choiceBasisVec`, `orthantManifold`, `orthantFlow`, `orthantOneParamGroup`, `movingDiskOrthantOneParamGroup` |
| `QuantumDeviations.lean` | Section 8 (D1)–(D3) | `exists_isSymmetric_ne_observableOp`, `commute_observableOp`, `exists_impossibleMeas_commute_observableOp`, `exists_functionalRel_ne_algebraicRelation`, `finrank_choiceSpace`, `prod_numOutcomes_le_finrank_of_nontrivial_meets` |
| `EventDeviations.lean` | Section 8 (D4)–(D5) | `quantumTrace_iInf_eq_zero_of_conflict`, `outcomeSubspace_orthocomplement_prob_ne_neg_prob`, `outcomeSubspace_sup_prob_ne_disj_prob`, `exists_pureState_agreeing_with_mixedState_of_mem_vertexHullPolytope`, `pureStateOp_convexPureStateVec_ne_mixed_trace` |
| `OrthantDeviations.lean` | Section 8 (D6)–(D8) | `exists_ray_disjoint_orthantManifold`, `ray_choiceBasisVec_disjoint_movingDiskOrthantManifold`, `superposition_fails_orthantManifold`, `movingDiskOrthantFlow_not_linear`, `movingDiskOrthantFlow_not_inner_preserving`, `movingDiskOrthantFlow_not_isometry`, `movingDiskOrthantFlow_not_linearIsometry` |
| `MeyerKayAffine.lean` | Appendix 3 | `PreservesConvexComboOn`, `exists_affineMap_eqOn_of_preserves_convexCombo`, `exists_linearMap_eqOn_iff_preserves_convexCombo_and_map_zero`, `exists_linearMap_eqOn_of_preserves_convexCombo_of_notMem_affineSpan`, `zero_notMem_affineSpan_phiPolytope`, `composedMixtureFlow`, `movingDisk_two_midpoint_approx` |
