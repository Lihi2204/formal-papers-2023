# Bounds for Moments of $\ell$-Torsion in Class Groups (`arXiv:2309.07204v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Peter Koymans and Jesse Thorner, *Bounds for moments of $\ell$-torsion in class groups* (`arXiv:2309.07204v1`, submitted 2023-09-13; published in *Mathematische Annalen* 390 (2024), no. 2, 3221–3237), formalized from `TorsionV7.tex`.

## Axioms

In addition to the standard Lean 4 foundational axioms (`propext`, `Classical.choice`, `Quot.sound`), the downstream analytic results in `HighTorsionBound.lean`, `MomentBounds.lean`, `DihedralFiberBound.lean`, and `DihedralExtensions.lean` rely on one `PaperLib` `@[megatheorem]` declaration:

- `NumberField.lemkeOliverThornerZaman_primeCount` (in `PaperLib.NumberTheory.Chebotarev.ApproximateArtin`): the prime-counting lower bound in degree-$d$ number field families proved by R. J. Lemke Oliver, J. Thorner, and A. Zaman (*An approximate form of Artin's holomorphy conjecture and non-vanishing of Artin $L$-functions*, *Invent. Math.* 235 (2024), 893–971, proof of Theorem 2.4; cited as Theorem 5.1 in `TorsionV7.tex`).

All other results—including Lemma 3.2, Theorem 3.3, Lemmas 4.1–4.7, and the group-theoretic, ray-class, and conductor-discriminant infrastructure for Corollary 1.2—use only the standard Lean axioms. The canonical list of axioms used by the formalization is tracked in `formalization.yaml` under `status.axioms`.

## Formalization Notes

All line references below refer to the LaTeX source `TorsionV7.tex` of Peter Koymans and Jesse Thorner, *Bounds for moments of $\ell$-torsion in class groups* (`arXiv:2309.07204v1`, *Mathematische Annalen* 390 (2024), no. 2, 3221–3237, DOI `https://doi.org/10.1007/s00208-024-02839-3`).

### 1. Lemma 4.2 (lines 439–442): Principality and Absolute Norm

#### Source statement

Lines 439–442 of `TorsionV7.tex` state:

> If $\mathfrak{a} \in \mathcal{I}_F$, then there exists $\alpha \in F^\times$ such that $H_F(\alpha) \ll \mathrm{N}_{F/\mathbb{Q}}(\alpha)$ and $\mathfrak{a} = (\alpha)$.

Here $\mathcal{I}_F$ is defined in Section 2 (line 290) as the set of all nonzero ideals of $\mathcal{O}_F$.

#### Note

1. **Missing principality hypothesis**: When $|\mathrm{Cl}_F| > 1$, a non-principal ideal $\mathfrak{a} \in \mathcal{I}_F$ has no single generator $\alpha \in F^\times$ satisfying $\mathfrak{a} = (\alpha)$. Downstream in Lemma 4.3 (line 452), Lemma 4.2 is applied solely to principal ideals of the form $I \mathfrak{C}_i$.
2. **Absolute norm vs. signed field norm**: Reading $\mathrm{N}_{F/\mathbb{Q}}(\alpha)$ literally as the signed algebraic field norm rather than $|\mathrm{N}_{F/\mathbb{Q}}(\alpha)| = \mathrm{N}_{F/\mathbb{Q}}(\mathfrak{a})$ fails for principal ideals whose generators all have negative field norm (in fields having no unit of norm $-1$), since $H_F(\alpha) \ge 1 > 0$.

#### Formal counterexamples

Both points are formally verified in `Papers/arxiv_2309_07204/HeightPrerequisites.lean`:

- `Papers.arxiv_2309_07204.erratum_lSmallGen_nonprincipal_counterexample`: in $F = \mathbb{Q}(\sqrt{-5})$, the nonzero ideal $\mathfrak{a} = (2, \sqrt{-5} - 1) = (2, 1 + \sqrt{-5}) \in \mathcal{I}_F$ is non-principal, so no $\alpha \in \mathcal{O}_F$ (or fractional generator $\alpha \in F$) satisfies $\mathfrak{a} = (\alpha)$.
- `Papers.arxiv_2309_07204.erratum_lSmallGen_signed_norm_counterexample`: in $F = \mathbb{Q}(\sqrt{3})$, the nonzero principal ideal $\mathfrak{a} = (1 - \sqrt{3})$ satisfies $\mathrm{N}_{F/\mathbb{Q}}(\alpha) = -2 < 0 < 1 \le H_F(\alpha)$ for every generator $\alpha \in F$ with $(\alpha) = \mathfrak{a}$, so no positive constant $C$ satisfies $H_F(\alpha) \le C \cdot \mathrm{N}_{F/\mathbb{Q}}(\alpha)$.

#### Amended statement

`Papers.arxiv_2309_07204.exists_generator_mulHeight₁_le_mul_absNorm` in `Papers/arxiv_2309_07204/HeightPrerequisites.lean` proves that for any number field $F$, there exists $C > 0$ (depending only on $F$) such that every nonzero **principal** ideal $\mathfrak{a} \subseteq \mathcal{O}_F$ admits a generator $\alpha \in \mathcal{O}_F$ with $\mathfrak{a} = (\alpha)$ and $H_F(\alpha) \le C \cdot \mathrm{N}_{F/\mathbb{Q}}(\mathfrak{a}) = C \cdot |\mathrm{N}_{F/\mathbb{Q}}(\alpha)|$ (and `exists_generator_mulHeight₁_le_mul_absNorm_of_isPrincipalIdealRing` specializes to PIDs).

### 2. Section 5 (lines 565, 599, 602): Omitted Dyadic Discriminant Window `(Q)` on $\mathcal{S}$

#### Source statements

In Section 5 of `TorsionV7.tex`:

- Line 565 defines $A_\ell(Q; H) := \{K \in \mathcal{S} : |\mathrm{Cl}_K[\ell]| \ge H\}$, followed immediately by Proposition 5.3 (line 569): $|A_\ell(Q; H)| \ll_\varepsilon \min\{|\mathcal{S}(Q)|, Q^{R/2 + \varepsilon} / H^R\}$ for $H, Q \ge 1$.
- Line 599 defines $B_\ell(Q; H) := \{K \in \mathcal{S} : H \le |\mathrm{Cl}_K[\ell]| < e H\}$.
- Line 602 (the shell-decomposition inequality in Section 5) writes $\sum_{K \in \mathcal{S}} |\mathrm{Cl}_K[\ell]|^r \le \sum_{0 \le j \le J} |B_\ell(Q; e^j)| \cdot (e^{j+1})^r$.

In all three places, the intended dyadic discriminant window $\mathcal{S}(Q) = \{K \in \mathcal{S} : Q < |d_K| \le 2Q\}$ (used in Theorem 1.1 and in the proof of Proposition 5.3 via $|A_\ell(Q; H)| \le |\mathcal{S}(Q)|$) is omitted from the notation $\mathcal{S}$.

#### Note

Read literally without intersecting with the dyadic window $(Q)$, the set $\{K \in \mathscr{F}_{\mathbb{Q}}^2 : |\mathrm{Cl}_K[2]| \ge 1\}$ equals all of $\mathscr{F}_{\mathbb{Q}}^2$ and is therefore infinite, whereas $|\mathscr{F}_{\mathbb{Q}}^2(1)| = 0$ (since every quadratic number field satisfies $|d_K| \ge 3 > 2$). Consequently, the literal unwindowed definitions do not satisfy the bound $|A_\ell(Q; H)| \le |\mathcal{S}(Q)|$ of Proposition 5.3 at $Q = 1, H = 1$.

#### Formal counterexample

`Papers.arxiv_2309_07204.erratum_highTorsionSet_unwindowed_infinite` in `Papers/arxiv_2309_07204/HighTorsionBound.lean` proves that the unwindowed set $\{K \in \mathscr{F}_{\mathbb{Q}}^2(\mathbb{C}) : 1 \le |\mathrm{Cl}_K[2]|\}$ equals all of `NumberField.extFamily ℚ ℂ 2` (since $|\mathrm{Cl}_K[2]| \ge 1$ for every $K$) and is therefore infinite (via the linear dyadic lower bound `NumberField.le_ncard_dyadicDiscrWindow_extFamily_rat_two`, $|\mathscr{F}_{\mathbb{Q}}^2(Q)| \ge Q / 32$ for $Q \ge 32$), while `NumberField.dyadicDiscrWindow (NumberField.extFamily ℚ ℂ 2) 1 = ∅`.

#### Amended statements

`Papers.arxiv_2309_07204.highTorsionSet` and `Papers.arxiv_2309_07204.torsionShell` in `Papers/arxiv_2309_07204/HighTorsionBound.lean` intersect with `NumberField.dyadicDiscrWindow S Q`, matching the intended meaning throughout Sections 1 and 5, and `exists_ncard_highTorsionSet_le` (Proposition 5.3) and `exists_sum_classGroupTorsionCard_rpow_le` (Theorem 1.1) are proved on these windowed sets.

## Source & Attribution

- **Title**: *Bounds for moments of $\ell$-torsion in class groups*
- **Author(s)**: Peter Koymans, Jesse Thorner
- **Copyright**: Copyright © 2023–2024 Peter Koymans, Jesse Thorner (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2309.07204v1 (`arXiv:2309.07204v1`); DOI: https://doi.org/10.1007/s00208-024-02839-3; *Mathematische Annalen* 390 (2024), no. 2, 3221–3237
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure and Source Correspondence

Every declaration lives inside `namespace Papers.arxiv_2309_07204` across the 12 modules under `Papers/arxiv_2309_07204/`.

| Module | Source Reference (`TorsionV7.tex`) | Key Declarations |
| --- | --- | --- |
| `Basic.lean` | §1–§2 (lines 138–306) | `classGroupTorsion`, `classGroupTorsionCard`, `relDegOnePowerGenSet`, `exists_dedekindZeta_residue_le_log_pow_of_two_le_finrank`, `exists_classGroupTorsionCard_le_sqrt_discr_mul_log_pow`, `exists_classGroupTorsionCard_le_discr_rpow` |
| `HeightPrerequisites.lean` | §4 Lemmas 4.2–4.6 (lines 439–486) | `exists_generator_mulHeight₁_le_mul_absNorm` (amended Lemma 4.2), `erratum_lSmallGen_nonprincipal_counterexample`, `erratum_lSmallGen_signed_norm_counterexample`, `exists_coprime_classRep_div_mulHeight₁_le` (Lemma 4.3), `exists_ncard_units_infinitePlace_le_bound` (Lemma 4.4), `exists_ncard_units_mul_mulHeight₁_le_bound` (Lemma 4.5), `exists_ncard_ringOfIntegers_mulHeight₁_le_bound` (Lemma 4.6) |
| `TorsionPointwiseBound.lean` | §3 Def. 3.1, Lemma 3.2, Theorem 3.3 (lines 310–420) | `ZLattice.IsMinkowskiBasis`, `exists_isMinkowskiBasis_euclidean` (Lemma 3.2), `exists_unitLogCellPartition`, `exists_quotientCard_mul_regulator_ge_of_relDegOnePrimeCount_pos`, `exists_classGroupTorsionCard_le_of_relDegOnePrimeCount_pos`, `exists_classGroupTorsionCard_le_of_mem_extFamily` (Theorem 3.3), `gaussianRationals_torsionPointwiseBound_witness` |
| `MinimalPolyBounds.lean` | §4 Lemma 4.7 (lines 488–517) | `adjoin_eq_top_of_spanSingleton_eq_relDegOne_pow`, `mulHeight₁_coeff_minpoly_le`, `spanSingleton_coeff_zero_minpoly_eq_pow`, `pow_under_le_denIdeal_coeff_minpoly`, `minpoly_properties_of_relDegOne_pow` (Lemma 4.7) |
| `AverageSBound.lean` | §4 Lemma 4.1 (lines 429–526) | `finite_support_relDegOnePowerGenSet`, `exists_sum_ncard_relDegOnePowerGenSet_le`, `exists_finset_sum_ncard_relDegOnePowerGenSet_le` (Lemma 4.1), `gaussianRationals_averageSBound_witness` |
| `HighTorsionBound.lean` | §5 Theorem 5.1, Corollary 5.2 (via `ApproximateArtin`), Proposition 5.3 (lines 537–599) | `NumberField.lemkeOliverThornerZaman_primeCount*` (Theorem 5.1), `NumberField.lemkeOliverThornerZaman_relDegOnePrimeCount*` (Corollary 5.2), `highTorsionSet`, `torsionShell`, `erratum_highTorsionSet_unwindowed_infinite`, `exists_ncard_highTorsionSet_le` (Proposition 5.3) |
| `MomentBounds.lean` | §1 Theorem 1.1, eqs. (1.12), (1.14), §5 (lines 230–267, 598–619) | `exists_sum_classGroupTorsionCard_rpow_le` (Theorem 1.1), `exists_sum_classGroupTorsionCard_rpow_le_symmetric`, `exists_sum_classGroupTorsionCard_rpow_le_prime_degree`, `exists_sum_classGroupTorsionCard_rpow_le_of_ge` / `_full_of_ge` (eq. (1.12)), `exists_sum_classGroupTorsionCard_quadratic_rat_le` (eq. (1.14)), `rat_quadratic_moment_joint_witness` |
| `DihedralStructure.lean` | §1 Corollary 1.2 group & discriminant setup (lines 268–283) | `dihedralPermSubgroup`, `dihedralRegularSubgroup`, `dihedralGroupMulEquivPerm`, `dihedralGroupMulEquivRegular`, `exists_sr_of_card_eq_two`, `ncard_subgroup_card_eq_two_le`, `natAbs_discr_eq_mul_sq_of_dihedral` |
| `RayClassTorsion.lean` | §1 Corollary 1.2 ray-class torsion estimates (Klüners' method) | `card_rayClassGroup_powKer_le`, `card_units_quotient_powKer_le_of_decomposition`, `ncard_degree_prime_subextensions_le_rayClassGroup_powKer`, `ncard_divisors_span_prime_sq_le` |
| `DihedralConductor.lean` | §1 Corollary 1.2 dihedral conductor decomposition (Klüners' method) | `relDiscr_eq_abelianConductor_pow_of_prime_finrank`, `abelianConductor_infinitePart_eq_empty_of_odd_finrank`, `exists_conductor_decomposition_of_dihedral` |
| `DihedralFiberBound.lean` | §1 Corollary 1.2 weighted quadratic moment & fiber bound | `isGalois_normalClosure_of_mem_galoisGroupFamily`, `exists_weighted_sum_classGroupTorsionCard_quadratic_rat_le`, `galoisDihedralOver`, `exists_quadratic_subfield_of_galois_dihedral`, `exists_ncard_galoisDihedralOver_le` |
| `DihedralExtensions.lean` | §1 Corollary 1.2 (lines 268–283) | `exists_ncard_dihedral_regular_cumulative_le`, `exists_ncard_dihedral_regular_le`, `exists_ncard_dihedral_perm_cumulative_le`, `exists_ncard_dihedral_perm_le`, `dihedral_cubic23_joint_witness` |
