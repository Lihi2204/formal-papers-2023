# Formalization of *On groups with same number of centralizers* (`arXiv:2305.17621`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of S. J. Baishya, *On groups with same number of centralizers* (`arXiv:2305.17621`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero additional axioms.

## Source & Attribution

- **Title**: *On groups with same number of centralizers*
- **Author(s)**: Sekhar Jyoti Baishya
- **Copyright**: Copyright © 2023 Sekhar Jyoti Baishya (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2305.17621 (`arXiv:2305.17621v1`); DOI: https://doi.org/10.1080/00927872.2023.2210666; Communications in Algebra
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Architecture

Every compiled definition, lemma, proposition, theorem, corollary, and concrete sharpness remark in `main.tex` (`arXiv:2305.17621`) is formalized in `namespace Papers.arxiv_2305_17621` across six concrete modules under `Papers/arxiv_2305_17621/`. All results are stated directly on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`Group.IsIsoclinic`, `Group.HasCentralizerCount`, `Group.IsCAGroup`, `Group.IsFGroup`, `Group.IsIGroup`, `Group.HasConjugateType`, `Group.ZClasses`, `Group.omega`, `IsExtraspecialPGroup`, `Group.ExtraspecialPlus`, `TauCeti.HeisenbergGroup`, `TauCeti.AffineGroup`, `TauCeti.IsFrobeniusComplement`, `DihedralGroup`, `QuaternionGroup`, `alternatingGroup`, `SplitMetacyclicGroup`, `Subgroup.IsCongruencePartition`).

### Paper Modules

- `Papers/arxiv_2305_17621/Basic.lean` — Sections 1–2: introductory counterexample, isoclinism invariants, repaired finite I-group transfer and sharpness witness, subgroup centralizer lower bounds, prime-order element bound, commutator-disjoint quotients, cyclic-by-prime semidirect central quotients, and extraspecial F-group realizations.
- `Papers/arxiv_2305_17621/SubgroupIsoclinism.lean` — Section 3 (Part 1): CA-group characterization, centerless-commutator isoclinism, dihedral and Frobenius central-quotient propositions, subgroup isoclinism criteria, prime-product and prime-cube central-quotient subgroup isoclinism, and maximal non-abelian subgroups of CA-groups.
- `Papers/arxiv_2305_17621/SmallCentralizer.lean` — Section 3 (Part 2): non-abelian subgroups of $n$-centralizer groups for $n \in \{4, 5, 7, 8, 9\}$ and derived subgroup orders and isomorphisms for $n \in \{4, 5, 6, 7, 9\}$.
- `Papers/arxiv_2305_17621/Examples.lean` — Section 3 sharpness witnesses ($Q_{16}$, $\mathrm{Aff}_1(\mathbb{F}_5)$, $Q_{24}$, $\mathrm{Aff}_1(\mathbb{F}_7)$, $D_{16}$, $A_4$).
- `Papers/arxiv_2305_17621/ConjugateType.lean` — Section 3 (Part 3): prime conjugate type $(p, 1)$, extraspecial subgroup rigidity, $C_p \times C_p$ central quotients, $4$- and $5$-centralizer isoclinism classifications on `QuaternionGroup 2` and `SplitMetacyclicGroup`, and nilpotent remark for $n \in \{5, 7, 9\}$.
- `Papers/arxiv_2305_17621/CongruencePartition.lean` — Section 3 (Part 4): congruence-partition proof of the elementary abelian central-quotient characterization for finite $(n + 2)$-centralizer groups of conjugate type $(n, 1)$.

### Reusable Library Modules (`PaperLib/GroupTheory/Centralizer/`)

Paper-independent group-theoretic foundations (group isoclinism, centralizer invariants and Neumann finiteness, Frobenius/semidirect/dihedral centralizer counting, extraspecial and Ito–Ishikawa $(p, 1)$ conjugate-type theory, prime-product and prime-cube central quotients, metacyclic quotients, and small-centralizer classifications for $n \le 9$) live in concrete leaves under `PaperLib/GroupTheory/Centralizer/`:
`Isoclinism`, `Invariant`, `Counting`, `Extraspecial`, `PrimeQuotient`, `MetacyclicQuotient`, `SmallCount`, `SmallCountSix`, `SmallCountEight`, and `SmallCountNine`.

## Statement Correspondence

| Source (`main.tex`) | Lean declaration (`Papers.arxiv_2305_17621.*`) | Module |
|---|---|---|
| Section 1 example (`main.tex:82`) | `intro_five_centralizer_not_isIsoclinic` | `Basic` |
| Proposition 2.1(a)–(f) (`main.tex:105-116`) | `prop_isoclinism_invariants` | `Basic` |
| Proposition 2.1(g) (`main.tex:102, 105-116`; see Formalization Notes) | `prop_isoclinism_isIGroup`, `prop_isoclinism_isIGroup_counterexample` | `Basic` |
| Theorem 2.2 (`main.tex:128-130`) | `thm_exists_isIsoclinic_center_le_commutator` | `Basic` |
| Theorem 2.3 (`main.tex:134-136`) | `thm_isIsoclinic_pGroup_same_conjugate_type` | `Basic` |
| Theorem 2.4 (`main.tex:141-143`) | `thm_exists_finite_isIsoclinic_of_hasCentralizerCount` | `Basic` |
| Lemma 2.5 (`main.tex:154-156`) | `lem_subgroup_centralizer_lower_bound`, `lem_subgroup_centralizer_lower_bound_ncard` | `Basic` |
| Lemma 2.6 (`main.tex:167-169`) | `lem_noncentral_prime_order_centralizer_bound` | `Basic` |
| Proposition 2.7 (`main.tex:180-182`) | `prop_quotient_disjoint_commutator_centralizer_count` | `Basic` |
| Proposition 2.8 (`main.tex:192-195`) | `prop_semidirect_cyclic_prime_centralizer_count` | `Basic` |
| Corollary 2.9 (`main.tex:204-206`) | `cor_exists_n_centralizer_ca_group` | `Basic` |
| Remark 2.10 (`main.tex:219-221`) | `rem_extraspecial_isIsoclinic`, `rem_prod_abelian_isIsoclinic` | `Basic` |
| Proposition 2.11 (`main.tex:227-229`) | `prop_exists_pow_two_centralizer_f_group_not_ca` | `Basic` |
| Proposition 3.1 (`main.tex:246-248`) | `prop_isCAGroup_iff_forall_nonabelian_center_eq`, `prop_isCAGroup_quotient_center_mulEquiv` | `SubgroupIsoclinism` |
| Corollary 3.2 (`main.tex:256-258`) | `cor_ca_group_center_commutator_eq_bot` | `SubgroupIsoclinism` |
| Proposition 3.3 (`main.tex:270-277`) | `prop_dihedral_quotient_subgroup_isoclinism` | `SubgroupIsoclinism` |
| Proposition 3.4 (`main.tex:293-295`) | `prop_sup_center_eq_top_iff_isIsoclinic` | `SubgroupIsoclinism` |
| Proposition 3.5 (`main.tex:303-305`) | `prop_centSet_eq_iff_isIsoclinic_of_quotient_center_mulEquiv` | `SubgroupIsoclinism` |
| Proposition 3.6 (`main.tex:316-318`) | `prop_quotient_center_mulEquiv_iff_isIsoclinic_of_isCAGroup` | `SubgroupIsoclinism` |
| Theorem 3.7 (`main.tex:326-328`) | `thm_prime_mul_prime_quotient_subgroup_isIsoclinic` | `SubgroupIsoclinism` |
| Proposition 3.8 (`main.tex:337-339`) | `prop_frobenius_quotient_center_centralizer_count` | `SubgroupIsoclinism` |
| Theorem 3.9 (`main.tex:351-359`) | `thm_small_centralizer_subgroup` | `SmallCentralizer` |
| Section 3 sharpness remarks (`main.tex:384`) | `rem_small_centralizer_subgroup_sharpness` | `Examples` |
| Proposition 3.10 (`main.tex:388-390`) | `prop_small_centralizer_commutator_card` | `SmallCentralizer` |
| Section 3 derived-subgroup remarks (`main.tex:401`) | `rem_small_centralizer_commutator_mulEquiv`, `rem_six_centralizer_nonisomorphic_commutators` | `SmallCentralizer`, `Examples` |
| Proposition 3.11 (`main.tex:408-411`) | `prop_conjugate_type_prime_isIsoclinic` | `ConjugateType` |
| Proposition 3.12 (`main.tex:419-422`) | `prop_extraspecial_subgroup_eq_top_of_centSet_eq` | `ConjugateType` |
| Proposition 3.13 (`main.tex:431-433`) | `prop_quotient_center_zmod_sq_isIsoclinic_heisenberg`, `prop_quotient_center_zmod_sq_isIsoclinic_extraspecial` | `ConjugateType` |
| Corollary 3.14 (`main.tex:442-444`) | `cor_quotient_center_zmod_sq_isIsoclinic` | `ConjugateType` |
| Proposition 3.15 (`main.tex:457-459`, `455`) | `prop_four_centralizer_isIsoclinic_quaternion`, `cor_four_centralizer_pairwise_isIsoclinic` | `ConjugateType` |
| Lemma 3.16 (`main.tex:467-469`) | `lem_maximal_nonabelian_subgroup_ca_group`, `lem_maximal_proper_nonabelian_subgroup_ca_group` | `SubgroupIsoclinism` |
| Proposition 3.17 (`main.tex:477-479`) | `prop_prime_cube_quotient_subgroup_isIsoclinic`, `prop_prime_cube_quotient_subgroup_isIsoclinic_ncard` | `SubgroupIsoclinism` |
| Section 3 nilpotent remark (`main.tex:490`, `82`) | `rem_nilpotent_small_centralizer_isIsoclinic` | `ConjugateType` |
| Proposition 3.18 (`main.tex:493-495`) | `prop_five_centralizer_isIsoclinic_metacyclic_or_extraspecial` | `ConjugateType` |
| Theorem 3.19 (`main.tex:509-511`) | `thm_conjugate_type_centralizer_count_ca_elem_abelian` | `CongruencePartition` |

## Formalization Notes

- **Proposition 2.1(g) (`main.tex:102, 105-116`, `arXiv:2305.17621`)**: Line 102 defines an *I-group* to be a **finite** group having exactly two conjugacy class sizes, while Proposition 2.1 assumes that $G$ is an $n$-centralizer group isoclinic with an arbitrary group $H$ and part (g) asserts that if $G$ is an I-group then $H$ is also an I-group. Without assuming that $H$ is finite, the conclusion fails: `QuaternionGroup 2` ($Q_8$) is a finite $4$-centralizer I-group (with conjugacy class sizes $\{1, 2\}$) isoclinic with the infinite group `QuaternionGroup 2 × Multiplicative ℤ` ($Q_8 \times \mathbb{Z}$), which has the same set of conjugacy class sizes $\{1, 2\}$ but is infinite and therefore not an I-group. In `Papers/arxiv_2305_17621/Basic.lean`, `Papers.arxiv_2305_17621.prop_isoclinism_isIGroup_counterexample` proves this counterexample under standard Lean axioms, `Papers.arxiv_2305_17621.prop_isoclinism_invariants` proves the unconditional equality `Group.conjClassSizes G = Group.conjClassSizes H`, and `Papers.arxiv_2305_17621.prop_isoclinism_isIGroup` proves the repaired statement with the added finiteness hypothesis `[Finite H]`.
