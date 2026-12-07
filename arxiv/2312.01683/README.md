# Formalization of `arXiv:2312.01683v3`: *Copositivity criteria of a class of fourth order 3-dimensional symmetric tensors*

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of:

- **Authors**: Yisheng Song, Jinjie Liu
- **Title**: *Copositivity criteria of a class of fourth order 3-dimensional symmetric tensors*
- **Preprint**: `arXiv:2312.01683v3` (https://arxiv.org/abs/2312.01683)

All theorems, propositions, lemmas, corollaries, counterexamples, and amended statements are
formalized inside `namespace Papers.arxiv_2312_01683` on the canonical shared carriers
`CubicTensor m n ℝ` and `Matrix (Fin n) (Fin n) ℝ` and verified under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

This file records minor, repairable mathematical discrepancies identified in the compiled source
`main.tex` (`arXiv:2312.01683v3`, *"Copositivity criteria of a class
of fourth order 3-dimensional symmetric tensors"* by Yisheng Song and Jinjie Liu), together with
the formal counterexamples and sharp amended theorems proved under standard Lean axioms in
`namespace Papers.arxiv_2312_01683`.

1. **Theorem 1.3 Part 1 (`main.tex:194-195`, `arXiv:2312.01683v3`) — Zero-diagonal boundary failure in the non-strict copositivity criterion**:
   - **Source claim**: For a 3rd-order 2-dimensional symmetric tensor $\mathcal{T} = (t_{ijk})$,
     `main.tex:194-195` states that $\mathcal{T}$ is copositive if and only if $t_{111} \ge 0$,
     $t_{222} \ge 0$, and either ($t_{112} \ge 0$ and $t_{122} \ge 0$) or
     $4 t_{111} t_{122}^3 + 4 t_{112}^3 t_{222} + t_{111}^2 t_{222}^2 - 6 t_{111} t_{112} t_{122} t_{222} - 3 t_{112}^2 t_{122}^2 \ge 0$.
     When $t_{111} = 0$ and $t_{112} = 0$ (or symmetrically $t_{222} = 0$ and $t_{122} = 0$), the
     discriminant vanishes identically even if the remaining off-diagonal entry is negative.
   - **Formal counterexample**: `Papers.arxiv_2312_01683.cex_thm13_part1_boundary` (in
     `Papers/arxiv_2312_01683/BinaryTensors.lean`) constructs the symmetric tensor
     `mkSymm3D2 0 0 (-1) 1` ($t_{111} = t_{112} = 0$, $t_{122} = -1$, $t_{222} = 1$), which
     satisfies $t_{111} \ge 0$, $t_{222} \ge 0$, and `disc32 T = 0 ≥ 0`, yet evaluates to
     $\mathcal{T}x^3 = -2 < 0$ at $x = (1, 1)^\top \in \mathbb{R}^2_+$.
   - **Formalization**: Under the strict diagonal hypotheses $t_{111} > 0$ and $t_{222} > 0$, the
     paper's stated equivalence holds verbatim (`Papers.arxiv_2312_01683.IsSymmetric.isCopositive_three_two_iff`).
     Without restricting the diagonal entries to be strictly positive, the full sharp equivalence
     adds the boundary guards ($t_{111} = 0 \implies t_{112} > 0$) and
     ($t_{222} = 0 \implies t_{122} > 0$) to the discriminant branch, proved in
     `Papers.arxiv_2312_01683.IsSymmetric.isCopositive_three_two_iff_all`.

2. **Theorem 3.3(2) and Theorem 3.4(2) (`main.tex:358-425`, `main.tex:428-433`, `arXiv:2312.01683v3`) — Missing alternative sufficient/necessary branch in Case (2)**:
   - **Source claim**: Let $\mathcal{T} = (t_{ijkl})$ be a 4th-order 3-dimensional symmetric tensor
     satisfying the standing hypotheses of Section 3.1 ($|t_{ijkl}| = 1$, $t_{iiii} = 1$, and
     $t_{iiij} = t_{ijjj} = 1$ for all $i \neq j$). In Theorem 3.3(2), when two of
     $\{t_{1123}, t_{1223}, t_{1233}\}$ equal $-1$ and the third equals $1$ (say
     $t_{1123} = t_{1223} = -1$ and $t_{1233} = 1$), the paper states that $\mathcal{T}$ is
     strictly copositive *if and only if* the single matching off-diagonal even entry equals $1$
     (i.e. $t_{1122} = 1$). In the necessity proof (`main.tex:371-380`), the authors evaluate
     $\mathcal{T}x^4$ at $x = (1, 1, 1)^\top$ (`main.tex:371-374`) and at $x = (2, 2.1, 1)^\top$
     (`main.tex:375-380`), ruling out the cases where at least two of
     $\{t_{1122}, t_{1133}, t_{2233}\}$ equal $-1$, but overlooking the case
     $t_{1122} = -1$ with $t_{1133} = t_{2233} = 1$ (for which $\mathcal{T}x^4 = 21 > 0$ at
     $x = (1, 1, 1)^\top$).
   - **Formal counterexample**: `Papers.arxiv_2312_01683.thm33_counterexample` (on the concrete
     tensor `Papers.arxiv_2312_01683.cexThm33` in `Papers/arxiv_2312_01683/StrictCopositivity3D.lean`)
     proves that for $t_{1123} = t_{1223} = -1$, $t_{1233} = 1$, $t_{1122} = -1$, and
     $t_{1133} = t_{2233} = 1$, all standing hypotheses of Section 3.1 hold and $\mathcal{T}$ is
     strictly copositive on $\mathbb{R}^3_+ \setminus \{0\}$ even though $t_{1122} = -1 \neq 1$.
   - **Formalization**: When $t_{1123} = t_{1223} = -1$ and $t_{1233} = 1$, $\mathcal{T}$ is
     strictly copositive if and only if $t_{1122} = 1 \lor (t_{1133} = 1 \land t_{2233} = 1)$ (and
     analogously under index permutations). Both the paper's stated sufficiency direction
     (`Papers.arxiv_2312_01683.thm33_sufficiency`, `Papers.arxiv_2312_01683.thm34_sufficiency`)
     and the sharp repaired equivalences (`Papers.arxiv_2312_01683.thm33_case2_iff_repaired`,
     `Papers.arxiv_2312_01683.thm33_case2b_iff_repaired`,
     `Papers.arxiv_2312_01683.thm33_case2c_iff_repaired`,
     `Papers.arxiv_2312_01683.thm33_iff_repaired`, and
     `Papers.arxiv_2312_01683.thm34_iff_repaired`) are proved.

3. **Theorem 3.7(2) and Theorem 3.8(3) (`main.tex:462-467, 480-487, 524-536`; `main.tex:541-547`, `arXiv:2312.01683v3`) — Omitted third clause $t_{1112} = 1 \lor t_{1222} = 1$ in Case (2)**:
   - **Source claim**: Let $\mathcal{T} = (t_{ijkl})$ be a 4th-order 3-dimensional symmetric
     $\pm 1$ tensor with $t_{iiii} = t_{iijj} = 1$ for all $i, j$. In Theorem 3.7(2), when two of
     $\{t_{1123}, t_{1223}, t_{1233}\}$ equal $-1$ and one equals $1$ (say
     $t_{1123} = t_{1223} = -1$ and $t_{1233} = 1$), the paper states that $\mathcal{T}$ is
     copositive if and only if $(t_{1112} = 1 \lor t_{1113} = 1) \land (t_{1222} = 1 \lor t_{2223} = 1)$.
     In the sufficiency proof (`main.tex:524-536`), the authors verify the three combinations
     $(t_{1112}, t_{1222}) = (1, 1)$, $(t_{1112}, t_{2223}) = (1, 1)$, and
     $(t_{1113}, t_{1222}) = (1, 1)$, but overlook the fourth combination where
     $t_{1112} = t_{1222} = -1$ and $t_{1113} = t_{2223} = 1$.
   - **Formal counterexample**: `Papers.arxiv_2312_01683.thm37_case2_counterexample`,
     `Papers.arxiv_2312_01683.not_isCopositive_cexThm37Case2`, and
     `Papers.arxiv_2312_01683.homogForm_cexThm37Case2_eval` (on
     `Papers.arxiv_2312_01683.cexThm37Case2` in `Papers/arxiv_2312_01683/Copositivity3D.lean`)
     show that when $t_{1123} = t_{1223} = -1$, $t_{1233} = 1$, $t_{1113} = t_{2223} = 1$, and
     $t_{1112} = t_{1222} = t_{1333} = t_{2333} = -1$, one has
     $\mathcal{T}x^4 = -47 < 0$ at $x = (2, 2, 1)^\top \in \mathbb{R}^3_+$.
   - **Formalization**: Adding the condition $t_{1112} = 1 \lor t_{1222} = 1$ (which excludes the
     single failing branch $t_{1112} = t_{1222} = -1$) yields a necessary and sufficient criterion,
     proved across all three index permutations in `Papers.arxiv_2312_01683.thm37_case2_iff_repaired`,
     `Papers.arxiv_2312_01683.thm37_case2b_iff_repaired`,
     `Papers.arxiv_2312_01683.thm37_case2c_iff_repaired`,
     `Papers.arxiv_2312_01683.thm37_case2_isCopositive`,
     `Papers.arxiv_2312_01683.thm37_case2b_isCopositive`,
     `Papers.arxiv_2312_01683.thm37_case2c_isCopositive`,
     `Papers.arxiv_2312_01683.thm38_iff_repaired`, and
     `Papers.arxiv_2312_01683.thm38_isCopositive`.

4. **Theorem 3.11(1) and Theorem 3.11(2) (`main.tex:581-589`, `arXiv:2312.01683v3`) — Omitted lower bounds on remaining $t_{iijj}$ / $t_{iiij}$ entries (and Theorem 3.7(2) pairing condition)**:
   - **Source claim**: Theorem 3.11 applies diagonal rescaling to Theorems 3.4(2) and 3.8(3).
     - In Part (1) (`main.tex:586-587`), the paper states lower bounds on $t_{iiij} \ge t_{iiii}^{3/4} t_{jjjj}^{1/4}$
       and on the single matching pair $t_{iijj} \ge \sqrt{t_{iiii} t_{jjjj}}$ (e.g. $t_{1122}$ in
       branch (a)), but omits the $-1$ rescaled lower bounds
       $t_{iijj} \ge -\sqrt{t_{iiii} t_{jjjj}}$ on the other two pairs $(i, j)$ that were inherited
       from Theorem 3.4(2) (where every $t'_{iijj} \ge -1$).
     - In Part (2) (`main.tex:588`), the paper states $t_{iijj} \ge \sqrt{t_{iiii} t_{jjjj}}$ and
       writes "there is at least one $t_{sssr} \in \{t_{iiij}, t_{iiik}; \dots\}$" with
       $t_{sssr} \ge t_{ssss}^{3/4} t_{rrrr}^{1/4}$, omitting both (i) the $-1$ rescaled lower
       bounds $t_{iiij} \ge -t_{iiii}^{3/4} t_{jjjj}^{1/4}$ on all remaining $t_{iiij}$ entries
       (inherited from Theorem 3.8(3)) and (ii) the paired three-clause structure from Theorem
       3.7(2) / 3.8(3) (requiring one from each negative-$t_{iijk}$ row plus the third clause
       $t'_{1112} \ge 1 \lor t'_{1222} \ge 1$ in branch (a), and analogously in (b), (c)).
   - **Formal counterexamples**:
     - `Papers.arxiv_2312_01683.cex_thm311_part1_omitted_hiijj` (in
       `Papers/arxiv_2312_01683/ApplicationsInequalities.lean`) exhibits
       `mkSymm4D3 1 1 1 1 (-10) 1 1 1 1 1 1 1 (-1) (-1) 1`, which satisfies every explicit
       hypothesis of Theorem 3.11(a)+(1) yet evaluates to $-50 < 0$ at $x = (1, 0, 1)^\top$.
     - `Papers.arxiv_2312_01683.cex_thm311_part2_omitted_hiiij` exhibits
       `mkSymm4D3 1 1 1 1 1 1 1 1 1 (-100) 1 1 (-1) (-1) 1`, which satisfies every explicit
       hypothesis of Theorem 3.11(a)+(2) as well as all four positive bounds
       $t_{1112} = t_{1113} = t_{1222} = t_{2223} = 1$, yet evaluates to $-388 < 0$ at
       $x = (1, 0, 1)^\top$.
   - **Formalization**: Restoring the omitted lower bounds $t_{iijj} \ge -\sqrt{t_{iiii} t_{jjjj}}$
     in Part (1) (`Papers.arxiv_2312_01683.thm311_part1_isStrictlyCopositive`) and restoring both
     $t_{iiij} \ge -t_{iiii}^{3/4} t_{jjjj}^{1/4}$ and the three-clause Theorem 3.7(2) pairing
     conditions in Part (2) (`Papers.arxiv_2312_01683.thm311_part2_isCopositive`) establishes
     both parts across all three branches (a), (b), and (c).

5. **Theorem 3.12(v)–(vii) (`main.tex:611-619`, `arXiv:2312.01683v3`) — Missing cross terms in the parenthetical compact forms**:
   - **Source claim**: Items (v), (vi), and (vii) each state a valid expanded strict inequality on
     $\mathbb{R}^3_+ \setminus \{0\}$, followed by a parenthetical compact rewrite:
     - (v) `main.tex:613`: $(x_1 - x_2 + x_3)^4 > 12(x_1^2x_2^2 + x_2^2x_3^2)$ (drops
       $+8(x_1^3x_2 + x_1x_2^3 + x_2^3x_3 + x_2x_3^3)$; fails at $(1, 1, 0)$);
     - (vi) `main.tex:616`: $(x_2 - x_1 + x_3)^4 > 12(x_1^2x_3^2 + x_2^2x_1^2)$ (drops
       $+8(x_1^3x_2 + x_1x_2^3 + x_1^3x_3 + x_1x_3^3)$; fails at $(1, 1, 0)$);
     - (vii) `main.tex:619`: $(x_1 + x_2 - x_3)^4 > 12(x_1^2x_3^2 + x_2^2x_3^2)$ (drops
       $+8(x_1^3x_3 + x_1x_3^3 + x_2^3x_3 + x_2x_3^3)$; fails at $(1, 0, 1)$).
     In each case, expanding $(u - v + w)^4$ produces $-4(u^3v + uv^3 + v^3w + vw^3)$ rather than
     $+4(u^3v + uv^3 + v^3w + vw^3)$, so the compact rewrite omits $+8(u^3v + uv^3 + v^3w + vw^3)$.
   - **Formal counterexamples and repairs**: `Papers.arxiv_2312_01683.thm312_v_expanded`,
     `Papers.arxiv_2312_01683.thm312_vi_expanded`, and
     `Papers.arxiv_2312_01683.thm312_vii_expanded` prove the stated expanded inequalities;
     `Papers.arxiv_2312_01683.cex_thm312_v_parenthetical`,
     `Papers.arxiv_2312_01683.cex_thm312_vi_parenthetical`, and
     `Papers.arxiv_2312_01683.cex_thm312_vii_parenthetical` refute all three parenthetical forms;
     and `Papers.arxiv_2312_01683.thm312_v_compact_repaired`,
     `Papers.arxiv_2312_01683.thm312_vi_compact_repaired`, and
     `Papers.arxiv_2312_01683.thm312_vii_compact_repaired` prove the exact compact forms.

6. **Theorem 3.13(d) (`main.tex:637-640`, `arXiv:2312.01683v3`) — Typographical term error on the RHS of the expanded form**:
   - **Source claim**: The compact inequality $(x_2 + x_3 - x_1)^4 \ge 8x_2^2x_3(x_2 - 3x_1)$ in
     Theorem 3.13(d) (`main.tex:639`) and the left-hand side of the expanded display (`main.tex:637`)
     are exact, but the right-hand side of the expanded display (`main.tex:638`) prints
     $+4x_2x_3^3$ instead of $+4x_1x_2^3$.
   - **Formal counterexample and repair**: `Papers.arxiv_2312_01683.cex_thm313_d_expanded_typo`
     provides a counterexample to the literal typographical expanded display at $(x_1, x_2, x_3) = (10, 1, 10)$, while
     `Papers.arxiv_2312_01683.thm313_d_compact` proves the compact inequality and its exact
     equality condition $(x_1 = x_2 \land x_3 = 0) \lor (x_2 = 0 \land x_1 = x_3)$.

7. **Theorem 3.14(f) (`main.tex:656-658`, `arXiv:2312.01683v3`) — Copy-paste index typo in the equality condition**:
   - **Source claim**: Theorem 3.14(f) states $(x_3 + x_2 - x_1)^4 \ge 8(x_2x_3^3 - x_1x_3^3)$
     with equality if and only if "$x_2 = 0$ and $x_1 = x_3$" (copied from item (e) without
     permuting indices). At $(x_1, x_2, x_3) = (1, 0, 1)$, the left-hand side is $0$ while the
     right-hand side is $-8$.
   - **Formal counterexample and repair**: `Papers.arxiv_2312_01683.cex_thm314_f_eq_typo` refutes
     the equality condition $x_2 = 0 \land x_1 = x_3$ at $(1, 0, 1)$, and
     `Papers.arxiv_2312_01683.thm314_f_repaired` proves the inequality together with the true
     equality condition $x_3 = 0 \land x_1 = x_2$.

## Source & Attribution

- **Title**: *Copositivity criteria of a class of fourth order 3-dimensional symmetric tensors*
- **Author(s)**: Yisheng Song, Jinjie Liu
- **Copyright**: Copyright © 2023 Yisheng Song, Jinjie Liu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2312.01683 (`arXiv:2312.01683v3`); arXiv math.OC (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure & Source Correspondence

| Module | Paper Section & Items | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2312_01683/Defs.lean` | §1 Definition 1.1 (`main.tex:164-172`), Theorem 1.4 (`main.tex:214-216`), polynomial & contraction expansions | `IsEvenPosSemidef`, `IsEvenPosDef`, `IsSemipositive`, `IsStrictlySemipositive`, `IsSymmetric.isCopositive_iff_isSemipositive`, `IsSymmetric.isStrictlyCopositive_iff_isStrictlySemipositive`, `IsSymmetric.homogForm_three_two`, `IsSymmetric.homogForm_four_two`, `IsSymmetric.homogForm_four_three`, `IsSymmetric.vecContract_four_three_zero`, `IsSymmetric.vecContract_four_three_one`, `IsSymmetric.vecContract_four_three_two` |
| `Papers/arxiv_2312_01683/MatrixCriteria.lean` | §1 Theorem 1.1 (`main.tex:175-177`, Baston 1969), Theorem 1.2 (`main.tex:180-191`, $2\times 2$ and $3\times 3$ symmetric matrices) | `thm11_baston_copositive_iff`, `thm11_baston_tensor_copositive_iff`, `thm12_fin2_isCopositive_iff`, `thm12_fin2_isStrictlyCopositive_iff`, `thm12_fin3_isCopositive_iff`, `thm12_fin3_isStrictlyCopositive_iff` |
| `Papers/arxiv_2312_01683/BinaryTensors.lean` | §1 Theorem 1.3 Part 1 (`main.tex:194-195`, 3rd-order 2D symmetric tensors), §2 Lemma 2.1 (`main.tex:240-248`) | `disc32`, `IsSymmetric.isCopositive_three_two_iff`, `cex_thm13_part1_boundary`, `IsSymmetric.isCopositive_three_two_iff_all`, `IsSymmetric.isStrictlyCopositive_three_two_iff`, `quarticDiscPrime`, `forall_nonneg_quartic_nonneg_iff`, `IsSymmetric.isCopositive_four_two_unit_iff` |
| `Papers/arxiv_2312_01683/BinaryQuarticCorollaries.lean` | §2 Lemma 2.2 (`main.tex:250-271`), Corollary 2.1 (`main.tex:273-292`), Corollary 2.2 (`main.tex:299-305`), §1 Theorem 1.3 Part 2 (`main.tex:196-209`) | `IsSymmetric.isCopositive_four_two_pm_one_iff`, `IsSymmetric.isStrictlyCopositive_four_two_pm_one_iff`, `IsSymmetric.isStrictlyCopositive_four_two_of_ge_one`, `IsSymmetric.isCopositive_four_two_of_ge_one`, `rescale4D2`, `IsSymmetric.isStrictlyCopositive_four_two_of_bounds`, `IsSymmetric.isCopositive_four_two_of_bounds`, `disc42`, `IsSymmetric.isCopositive_four_two_iff` |
| `Papers/arxiv_2312_01683/StrictCopositivity3D.lean` | §3.1 Theorem 3.1 (`main.tex:311-348`), Corollary 3.2 (`main.tex:350-356`), Theorem 3.3 (`main.tex:358-425`), Theorem 3.4 (`main.tex:428-433`) | `IsUnitDiag31`, `thm31_isStrictlyCopositive`, `cor32_isStrictlyCopositive`, `thm33_sufficiency`, `thm33_counterexample`, `thm33_case1_iff`, `thm33_case2_iff_repaired`, `thm33_iff_repaired`, `thm34_sufficiency`, `thm34_iff_repaired` |
| `Papers/arxiv_2312_01683/Copositivity3D.lean` | §3.2 Theorem 3.5 (`main.tex:437-456`), Corollary 3.6 (`main.tex:458-460`), Theorem 3.7 (`main.tex:462-539`), Theorem 3.8 (`main.tex:541-547`) | `polyA`, `polyB`, `polyC`, `polyD`, `thm35_isCopositive`, `cor36_isCopositive`, `thm37_case1_iff`, `thm37_case1b_iff`, `thm37_case1c_iff`, `thm37_case2_isCopositive`, `thm37_case2_counterexample`, `not_isCopositive_cexThm37Case2`, `thm37_case2_iff_repaired`, `thm37_case2b_iff_repaired`, `thm37_case2c_iff_repaired`, `thm37_case3_iff`, `thm38_iff_repaired`, `thm38_isCopositive` |
| `Papers/arxiv_2312_01683/ApplicationsInequalities.lean` | §3.3 Theorems 3.9–3.11 (`main.tex:564-589`), §3.4 Theorems 3.12–3.14 (`main.tex:596-662`) | `isCopositive_iff_rescale4D3`, `isStrictlyCopositive_iff_rescale4D3`, `thm39_part1_isStrictlyCopositive`, `thm39_part2_isCopositive`, `thm310_isStrictlyCopositive`, `thm311_part1_isStrictlyCopositive`, `cex_thm311_part1_omitted_hiijj`, `thm311_part2_isCopositive`, `cex_thm311_part2_omitted_hiiij`, `thm312_i_compact`–`thm312_vii_compact_repaired`, `thm313_a`–`thm313_d_compact`, `thm314_e`–`thm314_g`, `isStrictlyCopositive_witnessTensor3D` |

See `## Formalization Notes` for details on the minor repairable discrepancies in
Theorem 1.3 Part 1, Theorem 3.3(2)/3.4(2), Theorem 3.7(2)/3.8(3), Theorem 3.11(1)–(2),
Theorem 3.12(v)–(vii), Theorem 3.13(d), and Theorem 3.14(f), along with their formal
counterexamples and sharp repaired characterizations.
