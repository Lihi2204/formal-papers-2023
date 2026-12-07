# Absolute Concentration Robustness in Rank-One Kinetic Systems (`arXiv:2304.03611v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 formalization of Eduardo R. Mendoza, Dylan Antonio SJ. Talabis,
Editha C. Jose, and Lauro L. Fontanil, *Absolute Concentration Robustness in Rank-One Kinetic
Systems* (`arXiv:2304.03611v1`, submitted `2023-04-07`), built under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) on top of canonical chemical reaction network carriers in
`PaperLib.Dynamics.ReactionNetwork`.

## Formalization Notes

All notes below apply to `arXiv:2304.03611v1` (`PYMRS_preprint.tex`, submitted `2023-04-07`).

1. **Running Example 1 (`PYMRS_preprint.tex`, line 204 — weak reversibility prose typo)**:
   - Line 204 states that Running Example 1 is *"both not t-minimal and weakly reversible"*. With $l = 3$ linkage classes and $t = 4$ terminal strong linkage classes (four terminal complexes $\{C_2, C_3, C_5, C_6\}$ and zero nontrivial cycles), it is neither $t$-minimal nor weakly reversible.
   - `runningExample1_structural_properties` in `Papers/arxiv_2304_03611/BasicSystems.lean` proves `¬ runningExample1.IsWeaklyReversible`, `¬ runningExample1.IsTMinimal`, and `¬ runningExample1.IsCycleTerminal`.

2. **Example 3.1.1 (`PYMRS_preprint.tex`, lines 370 and 392 — projected network onto `A` and length-1 arrow diagram)**:
   - For the network $\mathscr{N} = \{B \to A,\, 2A + B \to A + 2B\}$, removing species $B$ yields the projected one-species reactions $\{0 \to A,\, 2A \to A\}$ (printed as $\{0 \to A,\, A \to 2A\}$ in line 370), whose sorted reactant complexes are $0 < 2$ with arrow diagram $(\to, \leftarrow)$ and whose reactant complexes $B$ and $2A + B$ agree outside $A$, establishing stable ACR in $A$ via the Meshkat–Shiu–Torres theorem.
   - Conversely, removing species $A$ yields $\{B \to 0,\, B \to 2B\}$, which has only $p = 1$ distinct reactant complex ($B$) and length-one arrow diagram $(\longleftrightarrow)$, violating $p \ge 2$ in the Meshkat–Shiu–Torres theorem (as confirmed by the single-species network $\{A \to 0,\, A \to 2A\}$), and its reactant complexes differ in $A$.
   - `example312_properties` in `Papers/arxiv_2304_03611/BasicSystems.lean` records the exact projections $\{(0, 1), (2, 1)\}$ in $A$ and $\{(1, 0), (1, 2)\}$ in $B$, reactant agreement outside $A$, and stable ACR in $A$.

3. **Example 4.2.1 & line 635 (`PYMRS_preprint.tex`, lines 594 and 635 — basis vector length and necessity vs. sufficiency in `D` and `Z`)**:
   - In Example 4.2.1 (`{A, B, C, D, E}`), the generator of the one-dimensional stoichiometric subspace is the 5-vector $v = (1, 1, 1, 0, -1)$ (printed with a duplicate trailing $-1$ as $(1, 1, 1, 0, -1, -1)$ in line 594), whose $D$-coordinate is $0$.
   - Line 635 states that the systems in Examples 4.2.1 and 4.2.2 have ACR in species $D$ and $Z$, respectively. While $v_D = 0$ and $v_Z = 0$ satisfy the necessary condition of Theorem 4.1.1, neither network exhibits ACR in $D$ or $Z$ for arbitrary mass-action rate constants: for Example 4.2.1 with $k = (1, 1, 3, 3)$, both $(1, 1, 1, 1, 1)$ and $(1, 1, 1, 2, 1)$ are positive steady states with distinct $D$-concentrations $1 \neq 2$, and for Example 4.2.2 with $k = (1, 9, 1, 1)$, both $(1, 1, 2)$ and $(1, 4, 1/2)$ are positive steady states with distinct $Z$-concentrations $2 \neq 1/2$.
   - `exampleClass1AltC_properties`, `exampleClass2Alt_properties`, and `exampleClass1AltC_and_exampleClass2Alt_not_acr_D_Z` in `Papers/arxiv_2304_03611/Multistationary.lean` verify the rank-one structure, vanishing $D$/$Z$ coordinates, multistationarity, and the explicit non-ACR counterexamples.

4. **Section 5.1 (`PYMRS_preprint.tex`, lines 660 and 670 — positive equilibrium nonemptiness assumption)**:
   - Line 645 states the standing assumption $E_+(\mathscr{N}, K) \neq \emptyset$ throughout Section 5; Proposition 5.1.1(i) ($v_+(\mathscr{N}, K) = 0 \Leftrightarrow |E_+(\mathscr{N}, K)| = 1$) and Corollary 5.1.1(b) ($\mathscr{N}$ open and $v_+(\mathscr{N}, K) > 0 \Rightarrow$ multistationary) explicitly carry `(N.posEquilibria K).Nonempty` in `Papers/arxiv_2304_03611/EquilibriaVariation.lean`, since $E_+(\mathscr{N}, K) = \emptyset$ gives $m_{\mathrm{ACR}} = 0$ and $v_+ = 1$ regardless of openness.

5. **Section 5.3.3 (`PYMRS_preprint.tex`, line 900 — second bullet index and inequality formatting)**:
   - In the second bullet of Section 5.3.3 (`For i=2,...,10, v_+(N_i, K_i) = 0 < 0.60 = v_+(N, K) = \tilde{v}_+(N_i, K_i) = 19/20 = 0.95`), the two one-species ACR components in Table 5.3.1 are $i \in \{2, 10\}$ (since $i = 3, \dots, 9$ are the zero-ACR components in the preceding bullet), and the strict inequality between $v_+(\mathscr{N}, K) = 3/5 = 0.60$ and $\tilde{v}_+(\mathscr{N}_i, K_i) = 19/20 = 0.95$ is $0.60 < 0.95$.
   - `insulin_fid_and_coarsening_sharpness` in `Papers/arxiv_2304_03611/InsulinSignalingSharpness.lean` formalizes the exact sharpness relations $0 < 3/5 < 19/20 < 1$.

## Source & Attribution

- **Title**: *Absolute Concentration Robustness in Rank-One Kinetic Systems*
- **Author(s)**: Eduardo R. Mendoza, Dylan Antonio SJ. Talabis, Editha C. Jose, Lauro L. Fontanil
- **Copyright**: Copyright © 2023 Eduardo R. Mendoza, Dylan Antonio SJ. Talabis, Editha C. Jose, Lauro L. Fontanil (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2304.03611v1 (`arXiv:2304.03611v1`); arXiv math.DS (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module & Theorem Map

### Canonical Shared Carriers (`PaperLib.Dynamics.ReactionNetwork`)
- `PaperLib.Dynamics.ReactionNetwork.Basic`: `Dynamics.ReactionNetwork`, linkage classes, weak reversibility, `t`-minimality, cycle-terminality, stoichiometric map `N = Y ∘ I_a`, deficiency `δ = n - l - s`, and embedded/non-embedded subnetworks.
- `PaperLib.Dynamics.ReactionNetwork.Kinetics`: `PowerLawKinetics`, `IsReactantDetermined` (PL-RDK), `IsSFPair`, `MassActionKinetics`, Feinberg's deficiency-zero theorem (`posEquilibria_eq_complexBalanced_of_deficiency_zero`, Theorem 2.2.1), positive function factor equivalence (`ArePffEquivalent`, Definition 3.3.1 & Proposition 3.3.1), `HasACR`, and `HasStableACR`.
- `PaperLib.Dynamics.ReactionNetwork.LogParam`: `IsMultistationary`, `IsMonostationary`, `IsCoConservative` (Definition 4.1.1), `IsOpenNetwork`, `speciesHyperplane` (Definition 5.1.2), `IsPLP`, `IsCLP`, the Müller–Regensburger theorem (`isPLP_of_isWeaklyReversible_deficiencyZero_plRdk`), `ReactionDecomposition`, and active-species containment (`mem_activeSpeciesSet_of_hasACR_embeddedSubnetwork`, Proposition 5.3.1).
- `PaperLib.Dynamics.ReactionNetwork.OneSpecies`, `RankOneACR`, `MstWitnesses`: Projected one-species networks, arrow diagrams (`ArrowSign`, `ArrowDiagram`, `HasMstPattern`, Definition 3.1.1), the Meshkat–Shiu–Torres theorem (`exists_hasStableACR_iff_of_rank_one`, Theorem 3.1.1), and separation witnesses.

### Paper Formalization (`namespace Papers.arxiv_2304_03611`)
- `Papers/arxiv_2304_03611/BasicSystems.lean`:
  - Running Example 1 (Section 2.1–2.2): `runningExample1`, `runningExample1_structural_properties`, `runningExample1Kinetics`, `runningExample1Kinetics_isRDK_and_speciesRate`.
  - Example 3.1.1 (Section 3.1): `example312Network`, `example312_properties`.
- `Papers/arxiv_2304_03611/ExtensionProblem.lean`:
  - Example 3.2.1 (Section 3.2): `example321Network`, `example321_structural_and_mst_pattern`, `example321Kinetics`, `example321Kinetics_properties`, `example321_counterexample`, `example321_acr_of_strictMono_exponents`.
  - Homogeneous PL-quotients (Section 3.3): `homogeneousPLQuotient` (Definition 3.3.2), `IsHomogeneousPLQuotientOf`, `arePffEquivalent_homogeneousPLQuotient` (Proposition 3.3.1), `hasACR_and_hasStableACR_iff_of_isHomogeneousPLQuotientOf`, `exists_hasStableACR_iff_of_homogeneousPLQuotient` (Proposition 3.3.2).
- `Papers/arxiv_2304_03611/Multistationary.lean`:
  - Necessary condition & corollaries (Section 4.1): `stoichSubspace_le_speciesHyperplane_of_isMultistationary` and `basis_apply_eq_zero_of_isMultistationary` (Theorem 4.1.1), `numACRSpecies_le_sub_card_support` (Corollary 4.1.1), `not_hasACR_of_isCoConservative_of_isMultistationary` and `numACRSpecies_eq_zero_of_isCoConservative_of_isMultistationary` (Corollary 4.1.2).
  - Rank-one multistationary examples (Section 4.2): `exampleClass1AltC`, `exampleClass1AltCBasis`, `exampleClass1AltC_properties` (Example 4.2.1), `exampleClass2Alt`, `exampleClass2AltBasis`, `exampleClass2Alt_properties` (Example 4.2.2).
- `Papers/arxiv_2304_03611/EquilibriaVariation.lean`:
  - Equilibria variation & bounds (Section 5.1–5.3): `equilibriaVariation` (Definition 5.1.1), `equilibriaVariation_eq_zero_iff` and `equilibriaVariation_eq_one_iff` (Proposition 5.1.1), `one_div_numSpecies_le_equilibriaVariation_of_isMultistationary` and `isMultistationary_of_isOpenNetwork_of_equilibriaVariation_pos` (Corollary 5.1.1), `card_support_div_numSpecies_le_equilibriaVariation_of_isMultistationary` (Proposition 5.1.2), `transformedEquilibriaDiffSet`, `transformedEquilibriaDiffSubspace`, `numACRSpecies_le_sub_finrank_diffSubspace`, `finrank_diffSubspace_div_numSpecies_le_equilibriaVariation` (Proposition 5.1.3), `one_sub_finrank_div_le_equilibriaVariation_of_isPLP`, `one_sub_kineticRank_div_le_equilibriaVariation_of_isWeaklyReversible_deficiencyZero_plRdk`, `numNonACRSpecies_embeddedSubnetwork_eq` and `equilibriaVariation_embeddedSubnetwork_sub_nonEmbedded_bounds` (Proposition 5.3.2), `equilibriaVariation_le_embeddedSubnetwork_of_isIndependent` (Proposition 5.3.3).
- `Papers/arxiv_2304_03611/CarbonCycleModels.lean`:
  - Schmitz carbon cycle model (Example 5.1.1): `schmitzNetwork`, `schmitzKinetics` (general positive rate constants `k`), `schmitz_structural_properties`, `schmitz_equilibriaVariation_and_monostationary`.
  - Anderies et al. carbon cycle model (Example 5.2.1): `anderiesNetwork`, `anderies_structural_numbers`, `anderies_regime_analysis`.
- `Papers/arxiv_2304_03611/InsulinSignalingSharpness.lean`:
  - Metabolic insulin signaling sharpness (Section 5.3.3): `insulin_fid_and_coarsening_sharpness`, `sharpnessWitness20`, `sharpnessWitness20Kinetics`, `sharpnessWitness20Fid`, `sharpnessWitness20AB`, `sharpnessWitness20SubKinetics`, `sharpnessWitness20_nonempty_and_numACR`, `sharpnessWitness20_satisfies_insulin_sharpness`.
