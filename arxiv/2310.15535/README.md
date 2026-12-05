# Integrable (3+1)-Dimensional Generalization for Dispersionless Davey–Stewartson System

Lean 4 formalization of **Antonio J. Pan-Collantes**, *"Integrable (3+1)-dimensional generalization for dispersionless Davey--Stewartson system"*, `arXiv:2310.15535v1` (`Qualitative Theory of Dynamical Systems`, Volume 23, article 151, 2024; DOI: `10.1007/s12346-024-01009-9`).

## Source & Attribution

- **Title**: *Integrable (3+1)-dimensional generalization for dispersionless Davey--Stewartson system*
- **Author(s)**: Antonio J. Pan-Collantes
- **Copyright**: Copyright © 2023 Antonio J. Pan-Collantes (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2310.15535 (`arXiv:2310.15535v1`); DOI: https://doi.org/10.1007/s12346-024-01009-9; Qualitative Theory of Dynamical Systems, Volume 23, article number 151, (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All compiled propositions, theorems, remarks, and PDE derivations of `arXiv:2310.15535v1` are formalized and proved in Lean under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), without external pillar axioms or open-conjecture hypotheses:

- **Contact Lax Pairs and Dispersionless Preliminaries (`PaperLib/Analysis/PDE/ContactLaxPair.lean`, `Papers/arxiv_2310_15535/LaxCompatibility.lean`)**:
  - Formalization of first-order dispersionless PDE systems in `(3+1)` dimensions (eq. (1)), contact Lax pairs (eq. (2)), contact vector fields $X_h$ and contact bracket $\{f, g\}$ on $\mathbb{R}^5$, Darboux contact form bridge $dz + p\,dx$ on $\mathbb{R}^3$, and proof of **Proposition 1** (eq. (3): $[L, M]\chi = 0 \iff f_t - g_y + \{f, g\} = 0$ on open domains for $C^2$ Lax functions).
  - Chain-rule zero-curvature expansion (eq. (4)) and **Remark 1** (eq. (7): reduction of a $z$-independent contact Lax pair to a $(2+1)$D symplectic Hamiltonian Lax pair).
- **The `(3+1)`D System, Evolutionary Determinant, and Lax Pair (`Papers/arxiv_2310_15535/LaxCompatibility.lean`)**:
  - Equivalence between the six-equation system (10) and its first-order $6 \times 6$ dispersionless matrix representation, closed-form evaluation of the $z$-evolutionary determinant $c v (3 c u^4 v - 4 q u^3 - 16 r v^3 + 4 s u^2 v)$ (eq. (11)), and invertibility of the evolutionary matrix whenever the determinant is nonzero.
  - **Theorem 1 (Lax-pair compatibility)** (eqs. (12), (14), and (15)): exact identification of the explicit operators $L, M$ with $\partial_y - X_f$, $\partial_t - X_g$ for $f = u + v/p$ and $g = r p^2 + w p + s + q/p + c v^2/p^2$, Laurent polynomial expansion of $f_t - g_y + \{f, g\}$, and full two-way equivalence between solving system (10) and Lax-pair compatibility on $\{p \neq 0\}$.
  - **Remarks 2 and 3**: specialization at $c = q = s = 0$ to Sergyeyev's four-component `(3+1)`D system (eq. (13)), proof that $(f, g)$ lies outside Sergyeyev's polynomial (eq. (5)) and simple-pole rational (eq. (6)) admissible classes, and a smooth strictly $(3+1)$-dimensional solution witness with $\partial_z r = 1 \neq 0$ and nonzero evolutionary determinant (`exists_strictly_3d1_nuevo4D_solution`).
- **Reduction to and Lifting from `(2+1)`D Dispersionless Davey–Stewartson (`Papers/arxiv_2310_15535/DaveyStewartsonReduction.lean`)**:
  - Equivalence between the three-field dDS system (eq. (8)) and the two-field eliminated dDS system (eq. (9)) for $\delta \neq 0$.
  - **Theorem 1 ($c = -1$ dDS generalization)**: reduction under $\mathbf{u}_z = 0$ (eq. (16)) and $r = 1$ to the `(2+1)`D system (17) with compatible Hamiltonian Lax pair; equivalence under $(u, v, w, q, s) = (S_y, \frac{1}{4}\delta U, -2S_x, -\frac{1}{2}\delta U S_y, \frac{1}{2}\delta W - S_y^2)$ with system (18) (eqs. (18a)–(18c)); rearrangements eqs. (19)–(21) eliminating $W$ to yield dDS (eq. (9)); and a converse Poincaré rectangle-potential theorem lifting any smooth dDS solution $(U, S)$ with $U \neq 0$ on an open convex box to a solution of system (10) admitting compatible contact and Hamiltonian Lax pairs, together with a global non-constant smooth witness (`exists_nonconstant_dDS_witness`).

Standing smoothness (`ContDiffOn ℝ 2` / `ℝ 3` / `ℝ 4`) and nonvanishing denominators ($p \neq 0$, $v \neq 0$, $\delta \neq 0$, $U \neq 0$) from Section 2 ("All functions under consideration are tacitly assumed smooth enough to ensure the validity of all computations") are stated explicitly in Lean hypotheses.

## Module Mapping

| Source Location (`arXiv:2310.15535v1`) | Lean File | Key Declarations |
|:--- |:--- |:--- |
| Section 2 (Dispersionless systems, Contact Lax pairs, Proposition 1, Remark 1) | `PaperLib/Analysis/PDE/ContactLaxPair.lean` | `ContactLaxPair.IsDispersionlessSolutionOn`, `ContactLaxPair.darbouxPlusContactForm`, `ContactLaxPair.contactBracket`, `ContactLaxPair.isCompatibleContactLaxPairOn_iff`, `ContactLaxPair.contactZeroCurvature_comp_state`, `ContactLaxPair.isCompatibleHamiltonianLaxPairOn_of_contact_pullback` |
| Sections 2–4 (System definitions, matrices, Lax operators, reductions, substitutions) | `Papers/arxiv_2310_15535/Defs.lean` | `IsDispersionlessSystem4D`, `admissiblePolyF`, `admissiblePolyG`, `admissibleRatF`, `admissibleRatG`, `IsDDSSystemOn`, `IsDDSOn`, `nuevo4DMatrices`, `nuevo4DEvolMatrix`, `nuevo4DEvolDet`, `IsNuevo4DSolutionOn`, `nuevo4DF`, `nuevo4DG`, `nuevo4DLaxL`, `nuevo4DLaxM`, `IsSergyeyevExample1SolutionOn`, `IsNuevo3DSolutionOn`, `IsSUWSolutionOn`, `subU`, `subV`, `subW`, `subQ`, `subS` |
| Section 2 (Prop. 1, eqs. (3)–(6)) & Sections 3–4 (eqs. (10)–(15), Theorem 1 Lax Pair, Remarks 2–3) | `Papers/arxiv_2310_15535/LaxCompatibility.lean` | `proposition_one_zero_curvature`, `eq_five_ext_zero_curvature`, `isNuevo4DSolutionOn_iff_dispersionless`, `nuevo4DEvolMatrix_det`, `isUnit_nuevo4DEvolMatrix`, `nuevo4DLaxL_eq_contactLaxL`, `nuevo4DLaxM_eq_contactLaxM`, `nuevo4D_zeroCurvature_laurent`, `theorem_one_lax_pair`, `remark_two_sergyeyev_example1`, `remark_three_not_admissible_poly`, `remark_three_not_admissible_rat`, `exists_strictly_3d1_nuevo4D_solution` |
| Section 2 (Remark 1, eqs. (7)–(9)) & Section 4 (eqs. (16)–(21), dDS reduction, box lift, witness) | `Papers/arxiv_2310_15535/DaveyStewartsonReduction.lean` | `isDDSOn_of_isDDSSystemOn`, `isDDSSystemOn_of_isDDSOn`, `isNuevo4DSolutionOn_zIndep_one_iff_isNuevo3DSolutionOn`, `isNuevo3DSolutionOn_implies_hamiltonian_lax`, `isNuevo3DSolutionOn_sub_iff_isSUWSolutionOn`, `suw_eq_rearranged_eq19`, `suw_diff_x_eq20`, `isDDSOn_of_isSUWSolutionOn`, `boxPotential`, `exists_isSUWSolutionOn_of_isDDSOn`, `isDDSOn_lifts_to_nuevo4D`, `exists_nonconstant_dDS_witness` |
| Sections 2–4 (Combined Theorem 1 & exports) | `Papers/arxiv_2310_15535/Umbrella.lean` | `theorem_one` |
