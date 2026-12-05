# Group-Frames for Banach Spaces (`arXiv:2305.01499v1`)

Lean 4 formalization of K. Mahesh Krishna, *Group-Frames for Banach Spaces* (`arXiv:2305.01499v1`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero external megatheorems or unproved hypotheses.

## Formalization Notes

The notes below record mathematical statement discrepancies identified while formalizing `GROUP_BANACH.tex` (`arXiv:2305.01499v1`).

### 1. Double-Commutant Generator Inclusion (Theorem 2.22, `GROUP_BANACH.tex`, lines 545–566)

- **Compiled source statement**: In Section 2, Theorem 2.22 (lines 545–550 of `GROUP_BANACH.tex` in `arXiv:2305.01499v1`), for an arbitrary group $G$, $1 \le p < \infty$, Banach space $\mathcal{X}$, and invertible isometric representation $\pi : G \to \mathcal{II}(\mathcal{X})$ admitting a group-$p$-USF generator pair $(f, \tau) \in \mathscr{F}_G(\pi, \mathcal{X})$, it is stated that
  $$f[\mathbb{I}^*(\pi(G)'')^{-1}, \mathbb{I}^*(\pi(G)'')]\tau \subseteq \mathscr{F}_G(\pi, \mathcal{X}).$$
- **Source of the discrepancy**: On line 556 of the proof (`GROUP_BANACH.tex`, lines 551–566), after identifying $\mathcal{X}$ with $\theta_f(\mathcal{X}) \subseteq \ell^p(G)$ and $\pi_g$ with $\Delta_g = \lambda_g|_{\theta_f(\mathcal{X})}$, Theorem 2.20 ($\lambda(G)' = \rho(G)''$, $\rho(G)' = \lambda(G)''$) and Theorem 2.21 ($\Phi : \rho(G)'' \xrightarrow{\sim} \lambda(G)''$, $\Phi(A) = J A J$) are cited to treat an arbitrary $U \in \mathbb{I}^*(\pi(G)'')$ as commuting with $\lambda_g|_{\theta_f(\mathcal{X})}$. However, on $\ell^p(G)$ it is the $J$-conjugate $\Phi^{-1}(V) = J V J$ rather than $V \in \lambda(G)''$ itself that belongs to $\rho(G)'' = \lambda(G)'$, and on a proper $\lambda(G)$-invariant subspace $\theta_f(\mathcal{X}) \subsetneq \ell^p(G)$ for a non-abelian group $G$ and $p \neq 2$, the double commutant $\pi(G)''$ inside $\mathcal{B}(\mathcal{X})$ can contain invertible linear isometries that break the $\ell^p(G)$ analysis-isometry condition.
- **Counterexample (`Papers/arxiv_2305_01499/PauliCounterexample.lean`)**: Let $G = Q_8$ (`QuaternionGroup 2`, finite discrete group of order $8$), $p = 4 \in [1, \infty)$, and $\mathcal{X} = \mathbb{C}^2$ (`EuclideanSpace ℂ (Fin 2)`), with $\pi$ given by the irreducible two-dimensional unitary Pauli representation `pauliQ8Rep`.
  1. For the Bloch-tetrahedron $2$-design vector $w_0 = (1 + \sqrt{3}, 1 + i)$, $\sum_{g \in Q_8} |\langle \pi_g w_0, z \rangle|^4 = \frac{8}{3} \|w_0\|_2^4 \|z\|_2^4$ for all $z \in \mathbb{C}^2$, so the normalized pair `(pauliQ8GeneratorDual, pauliQ8SynthVec)` belongs to `groupPUSFVectors ℂ 4 pauliQ8Rep` (`pauliQ8Generator_mem_groupPUSFVectors`).
  2. By Schur's lemma, $\pi(Q_8)' = \mathbb{C} I_{\mathbb{C}^2}$ and therefore $\mathbb{I}^*(\pi(Q_8)'') = \mathcal{II}(\mathbb{C}^2) = U(2)$ (`invertibleIsometriesIn_doubleCentralizer_pauliQ8Rep`).
  3. Choosing $U \in U(2)$ aligning $w_0$ with $\|w_0\|_2 e_0$ produces $(f_0 \circ U^{-1}, U \tau_0)$ in the double-commutant orbit whose $\ell^4(Q_8)$ analysis sum at the unit vector $e_0 = (1, 0)$ equals $\frac{3}{2} \neq 1$, giving a counterexample to the analysis-isometry condition (`pauliQ8_doubleCommutantOrbit_not_subset`, `exists_doubleCommutantOrbit_not_subset_groupPUSFVectors`).
- **Sharp verified repairs (`Papers/arxiv_2305_01499/FrameGenerators.lean`)**:
  1. **Abelian groups**: When $G$ is commutative (`[CommGroup G]`), $\pi(G)'' \subseteq \pi(G)'$, and the stated inclusion $f_0[\mathbb{I}^*(\pi(G)'')^{-1}, \mathbb{I}^*(\pi(G)'')]\tau_0 \subseteq \mathscr{F}_G(\pi, \mathcal{X})$ holds unconditionally for all $1 \le p \le \infty$ (`doubleCommutantOrbit_subset_groupPUSFVectors_of_commGroup`).
  2. **$J$-conjugated double commutant on $\ell^p(G)$**: For any (possibly non-abelian) group $G$ and $1 \le p < \infty$, combining Theorem 2.20 and Theorem 2.21 shows that for every $V \in \mathbb{I}^*(\lambda(G)'')$, its $J$-conjugate $J V J$ lies in $\mathbb{I}^*(\lambda(G)')$ and maps every $(f_0, \tau_0) \in \mathscr{F}_G(\lambda, \ell^p(G))$ into $\mathscr{F}_G(\lambda, \ell^p(G))$ (`invConj_doubleCommutant_mem_groupPUSFVectors_leftRegular`).
  3. **Scaled group translations**: For any group $G$, representation $\pi$, unit-norm scalar $\|c\| = 1$, and $h \in G$, the operator $c \pi_h \in \mathbb{I}^*(\pi(G)'')$ preserves $\mathscr{F}_G(\pi, \mathcal{X})$ (`unitSmulRep_doubleCommutant_mem_groupPUSFVectors`).

## Source & Attribution

- **Title**: *Group-Frames for Banach Spaces*
- **Author(s)**: K. Mahesh Krishna
- **Copyright**: Copyright © 2023 K. Mahesh Krishna (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2305.01499 (`arXiv:2305.01499v1`); arXiv math.FA (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, lemmas, propositions, theorems, and corollaries of `GROUP_BANACH.tex` (`arXiv:2305.01499v1`) are formalized inside `namespace Papers.arxiv_2305_01499` under standard Lean axioms:

1. **Introduction & Foundational Frame Theory (`Defs.lean`)**:
   - Parseval frames on Hilbert spaces and equivalence with unconditional Fourier reconstruction (`isParsevalFrame_iff_hasSum_inner_smul`), Hilbert group-frames (`IsHilbertGroupFrame`), unconditional Schauder frames (`IsUnconditionalSchauderFrameOn`), group-USFs (`IsGroupUSF`), and reduction of Hilbert group-frames to group-USFs (`IsHilbertGroupFrame.isGroupUSF`).
   - Strongly continuous invertible isometric representations (`IsInvertibleIsometricRep`), representation equivalence (`AreEquivReps`, `AreIsometricallyEquivReps`), invariant-subspace restrictions (`restrictRep`), $p$-USFs (`IsPUSF`), group-$p$-USFs (`IsGroupPUSF`, `IsGroupPUSFWith`), group-matrices (`IsGroupMatrix`), Holub-type retraction characterization (`isPUSF_iff_exists_isometry_retraction`), and idempotence/range properties of the Gramian operator (`IsPUSF.synthesisOp_comp_analysisOp`, `IsPUSF.gramianOp_comp_self`, `IsPUSF.range_gramianOp`).

2. **Regular Representations & Bicommutant Isomorphism (`RegularRep.lean`)**:
   - The $p$-left regular representation $\lambda$ (`leftRegularRep`) and $p$-right regular representation $\rho$ (`rightRegularRep`) on $\ell^p(G)$, together with the isometric coordinate-inversion involution $J$ (`invEquiv`).
   - The commutation theorem $\lambda(G)' = \rho(G)''$ and $\rho(G)' = \lambda(G)''$ for $1 \le p < \infty$ (`centralizer_leftRegularRange_eq_doubleCentralizer_rightRegularRange`, `centralizer_rightRegularRange_eq_doubleCentralizer_leftRegularRange`).
   - The algebra isomorphism $\Phi : \rho(G)'' \xrightarrow{\sim} \lambda(G)''$, $\Phi(A) = J A J$ (`invConjAlgEquiv`), preserving invertibility and isometries in both directions.

3. **Structural Characterizations of Group-$p$-USFs (`Characterizations.lean`)**:
   - Left-regular invariance of the analysis range (`IsGroupPUSF.leftRegularRep_mem_range_analysisOp`) and isometric equivalence of every group-$p$-USF representation with a subrepresentation of $\lambda$ (`IsGroupPUSFWith.areIsometricallyEquivReps_restrictLeftRegular`).
   - Group-matrix characterization (`IsPUSF.isGroupPUSF_iff_isGroupMatrix`), algebraic left-invariance characterization with canonical representation $\pi_g = \theta_\tau \lambda_g \theta_f$ (`IsPUSF.exists_rep_iff_leftInvariant`, `IsPUSF.frameRep`), commutation $\lambda_g \theta_f \theta_\tau = \theta_f \theta_\tau \lambda_g$ (`IsGroupPUSF.leftRegularCLM_comp_gramianOp`), and right-regular expansion characterizations (`IsPUSF.exists_rep_iff_gramianOp_hasSum_rightRegular_apply`, `IsPUSF.exists_rep_iff_gramianOp_single_hasSum_rightRegular`).

4. **Generator Sets, Commutant Orbits & Pauli Counterexample (`FrameGenerators.lean`, `PauliCounterexample.lean`)**:
   - Single-commutant isometric orbit invariance (`commutantVectorOrbit_subset_groupPUSFVectors`).
   - Sharp valid double-commutant generator theorems: abelian groups (`doubleCommutantOrbit_subset_groupPUSFVectors_of_commGroup`), $J$-conjugates of $\lambda(G)''$ isometries on $\ell^p(G)$ for arbitrary groups (`invConj_doubleCommutant_mem_groupPUSFVectors_leftRegular`), and unit-scaled group translations (`unitSmulRep_doubleCommutant_mem_groupPUSFVectors`), together with one-dimensional orbit equality and real-vs-complex path-connectedness dichotomy for the open problems at the end of Section 2 (`commutantVectorOrbit_eq_groupPUSFVectors_punit`, `isPathConnected_groupPUSFVectors_punit_complex`, `not_isPathConnected_groupPUSFVectors_punit_real`).
   - Explicit counterexample (`PauliCounterexample.lean`, `pauliQ8_doubleCommutantOrbit_not_subset`) on `QuaternionGroup 2` at $p = 4$ on `EuclideanSpace ℂ (Fin 2)` showing that unrestricted double-commutant orbit invariance does not hold for non-abelian groups when $p \neq 2$; see `## Formalization Notes`.

5. **Finite Gabor-Schauder Analysis (`MoyalFormula.lean`, `GaborDuality.lean`)**:
   - Character orthogonality on `AddChar G ℂ`, modulation, translation, and time-frequency shift operators (`tfShiftOp`, `tfShiftCLM`), projective commutation and inversion laws (`tfShiftCLM_add`, `tfShiftCLM_comm`, `tfShiftCLM_symm`), the Banach-space Schauder-Moyal formula (`schauderMoyal`), full-lattice inversion formula (`inversion_formula`), and the Hilbert-Schmidt orthonormal basis (`tfShiftONB`, `linearIndependent_tfShiftCLM`).
   - Subgroup Gabor-Schauder systems and frames (`IsGaborSchauderFrame`, `gaborFrameOp`), the adjoint subgroup $\Lambda^0$ (`adjointSubgroup`), commutation of time-frequency shifts with the frame operator (`tfShiftCLM_comp_gaborFrameOp`), canonical dual Gabor-Schauder frames (`canonicalDual_gaborSchauderFrame`, `exists_canonicalDual_gaborSchauderFrame`), the Fundamental Identity of Gabor-Schauder Frames / Janssen representation (`gaborFrameOp_eq_adjointSubgroup`, `janssen_representation`), the Schauder-Wexler-Raz criterion (`schauder_wexler_raz`), and partial Schauder Ron-Shen duality (`partial_ron_shen_duality`).

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2305_01499.lean` | Top-level umbrella re-exporting all modules |
| `Papers/arxiv_2305_01499/Defs.lean` | Section 1 & Section 2 core definitions, Holub retraction characterization, Gramian projection |
| `Papers/arxiv_2305_01499/RegularRep.lean` | $p$-left/right regular representations, involution $J$, commutation theorem, $\Phi(A) = J A J$ |
| `Papers/arxiv_2305_01499/Characterizations.lean` | Subrepresentation embedding, group-matrix, left-invariance, and right-regular characterizations |
| `Papers/arxiv_2305_01499/FrameGenerators.lean` | Single-commutant invariance, sharp valid double-commutant regimes, 1D generator structure |
| `Papers/arxiv_2305_01499/PauliCounterexample.lean` | `QuaternionGroup 2` ($p = 4$) counterexample to unrestricted double-commutant invariance |
| `Papers/arxiv_2305_01499/MoyalFormula.lean` | Finite abelian time-frequency shifts, Schauder-Moyal formula, inversion formula, HS basis |
| `Papers/arxiv_2305_01499/GaborDuality.lean` | Adjoint lattice $\Lambda^0$, canonical dual, Janssen identity, Wexler-Raz, Ron-Shen duality |
