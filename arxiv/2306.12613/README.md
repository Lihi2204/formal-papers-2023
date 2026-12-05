# The Characteristic Polynomial of Projections (`arXiv:2306.12613`)

Lean 4 formalization of Kate Howell and Rongwei Yang, *The Characteristic Polynomial of
Projections*, `arXiv:2306.12613v2` (2023; published in *Linear Algebra and its Applications*,
2024, `main.tex`).

> **Note on refuted literal claims:** Literal `Corollary 3.6` (non-self-adjoint involutions),
> `Theorem 3.7` (the $(2,2)$ block print slip $H$ vs $I - H$), `Equation (4.1)` (and the displayed
> matrix for $\rho(g_i)$ at `main.tex:357`), and `Theorem 4.2` / `Corollary 4.3` over $\mathbb{C}^n$
> ($n \ge 3$) are false as printed in `main.tex`. Each is disproved
> in Lean 4 under standard Lean axioms and accompanied by its sharp repaired theorem (see
> `## Refuted Key Results` below and [Formalization Notes](#formalization-notes)).

## Source & Attribution

- **Title**: *The characteristic polynomial of projections*
- **Author(s)**: Kate Howell, Rongwei Yang
- **Copyright**: Copyright © 2024 Kate Howell, Rongwei Yang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2306.12613v2 (`arXiv:2306.12613v2`); DOI: https://doi.org/10.1016/j.laa.2023.10.003; *Linear Algebra and its Applications*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Refuted Key Results

Four source statement discrepancies in `main.tex` (`arXiv:2306.12613v2`)
are formally disproved under standard Lean axioms and repaired in [Formalization Notes](#formalization-notes):

- **`Theorem 4.2` (`main.tex:387`, `arXiv:2306.12613v2`)** — refuted over
  $\mathbb{C}^3$ by
  `Papers.arxiv_2306_12613.exists_hyperplaneProjections_jointCharpoly_eq_not_areUnitarilySimilarFamily`
  (linearly independent complex hyperplane projections with basis unit normals and identical
  characteristic polynomials but distinct Bargmann invariants); repaired under real symmetry
  (`IsSymm`) by
  `Papers.arxiv_2306_12613.areUnitarilySimilarFamily_iff_jointCharpoly_eq_of_isHyperplaneProjection_isSymm`
  (and `_general`).
- **`Corollary 4.3` (`main.tex:398`, `arXiv:2306.12613v2`)** — refuted over $\mathbb{C}^3$ by
  `Papers.arxiv_2306_12613.exists_rankOneProjections_jointCharpoly_eq_not_areUnitarilySimilarFamily`
  (also answering `Problem 5.1(c)` at `main.tex:414` negatively); repaired under real symmetry
  (`IsSymm`) by
  `Papers.arxiv_2306_12613.areUnitarilySimilarFamily_iff_jointCharpoly_eq_of_rank_one_isSymm`
  (and `_general`).
- **`Corollary 3.6` (`main.tex:255`, `arXiv:2306.12613v2`)** — literal non-self-adjoint involution
  statement refuted by
  `Papers.arxiv_2306_12613.exists_involutions_jointCharpoly_eq_not_areUnitarilySimilarFamily`;
  repaired under `IsSelfAdjoint` / `unitaryGroup` by
  `Papers.arxiv_2306_12613.areUnitarilySimilarFamily_fin_two_iff_jointCharpoly_eq_of_isSelfAdjoint_sq_eq_one`
  and `Papers.arxiv_2306_12613.areUnitarilySimilarFamily_fin_two_iff_jointCharpoly_eq_of_unitary_sq_eq_one`.
- **`Theorem 3.7` (`main.tex:274`) & `Equation (4.1)` (`main.tex:357`, `main.tex:375`)** —
  print slips disproved by
  `Papers.arxiv_2306_12613.exists_posDef_contraction_not_isIdempotentElem_halmosTypoBlockQ` and
  `Papers.arxiv_2306_12613.exists_coxeterMatrix_jointCharpolyCoeff_two_ne_paper_eq31`, with
  corrected formulas proved in `Papers.arxiv_2306_12613.halmos_two_projections_decomposition` and
  `Papers.arxiv_2306_12613.jointCharpolyCoeff_two_titsMatrix`.

**Downstream results not formalized (depend on refuted claims):** None (all refuted statements
have sharp repaired versions proved in full, and none have unformalized downstream dependents).

## Section-to-Module Mapping

| Paper Section | Compiled Source (`main.tex`) | Lean Module (`Papers/arxiv_2306_12613/`) | Key Declarations (`Papers.arxiv_2306_12613.*`) |
| :--- | :--- | :--- | :--- |
| §1 Introduction | Definition 1.1, Remarks (lines 117–139) | `Preliminaries.lean` | `linearPencilHomog`, `linearPencil`, `jointCharpoly`, `eq_bot_or_eq_top_of_irreducible_jointCharpoly`, `hasEigenvalue_of_linear_dvd_jointCharpoly` |
| §2 Preliminaries | Eq. (2.1)–(2.7), Prop. 2.1, Lemma 2.2, Prop. 2.3 (lines 140–208) | `Preliminaries.lean` | `eval_jointCharpoly_eq_sum_plemeljCoeff`, `spectrum_eq_of_jointCharpoly_eq`, `jointCharpolyCoeff_one`, `jointCharpolyCoeff_two`, `jointCharpolyCoeff_sub_eq_iterated_pderiv_trace_cofactor` |
| §3.1 Unitary Equivalence | Def. 3.1, Thm. 3.2, Lemma 3.3, Thm. 3.4, Cor. 3.5–3.6 (lines 209–259) | `TwoProjections.lean` | `unitaryEquiv_iff_exists_unitary_mul_eq`, `specht_procesi_unitary_equiv_iff_trace_star_words`, `areUnitarilySimilarFamily_fin_two_iff_trace_pow_mul`, `areUnitarilySimilarFamily_pair_iff_jointCharpoly_eq`, `rank_eq_of_rename_swap_jointCharpoly_pair_eq`, `exists_involutions_jointCharpoly_eq_not_areUnitarilySimilarFamily`, `areUnitarilySimilarFamily_fin_two_iff_jointCharpoly_eq_of_isSelfAdjoint_sq_eq_one` |
| §3.2 The Structure of Two Projections (Part I) | Eq. (3.1), Thm. 3.7 (lines 260–277) | `HalmosBlock.lean` | `subspaceV11`, `subspaceV10`, `subspaceV01`, `subspaceV00`, `subspaceM0`, `subspaceM1`, `halmos_finrank_sum_eq_card`, `commute_iff_subspaceM0_eq_bot_and_subspaceM1_eq_bot`, `halmosGenericBlockP_mul_halmosGenericBlockQ_mul_halmosGenericBlockP`, `exists_posDef_contraction_not_isIdempotentElem_halmosTypoBlockQ`, `finrank_subspaceM0_eq_finrank_subspaceM1`, `halmos_two_projections_decomposition` |
| §3.2 The Structure of Two Projections (Part II) | Eq. (3.2)–(3.3), Thm. 3.8, Referee Proof (lines 278–328) | `HalmosCharpoly.lean` | `halmosQuadratic`, `jointCharpoly_halmosCommutingBlock`, `jointCharpoly_halmosGenericBlock`, `jointCharpoly_halmosBlock`, `jointCharpoly_two_projections_eq_of_halmos`, `exists_halmos_decomposition_and_jointCharpoly_eq`, `jointCharpoly_two_projections_eq`, `areUnitarilySimilarFamily_pair_of_jointCharpoly_eq_via_halmos`, `irreducible_halmosQuadratic` |
| §3.2 The Structure of Two Projections (Part III) | Generic position, Cor. 3.9–3.10 (lines 327–340) | `GenericPosition.lean` | `InGenericPosition`, `jointCharpoly_two_projections_exists_irreducible_factorization`, `inGenericPosition_iff_no_degree_one_dvd_jointCharpoly`, `not_inGenericPosition_of_odd_card` |
| §4.1 The Tits Representation | Coxeter systems, $\rho(g_i)$, $B$-unitarity, Eq. (4.1), Thm. 4.1 (lines 341–384) | `CoxeterHyperplanes.lean` | `titsAlpha`, `titsAlpha_eq_cos_pi_div`, `titsMatrix`, `titsFormMatrix`, `titsRepresentation_preserves_titsFormMatrix`, `jointCharpolyCoeff_one_titsMatrix`, `jointCharpolyCoeff_two_titsMatrix`, `exists_coxeterMatrix_jointCharpolyCoeff_two_ne_paper_eq31`, `eq_and_mulEquiv_of_jointCharpoly_nat_eq` |
| §4.2 Projections onto Hyperplanes | $p_i = \frac{I + \rho(g_i)}{2}$, Thm. 4.2, Cor. 4.3 (lines 385–402) | `CoxeterHyperplanes.lean` | `titsHyperplaneProj`, `IsHyperplaneProjection`, `exists_rankOneProjections_jointCharpoly_eq_not_areUnitarilySimilarFamily`, `exists_hyperplaneProjections_jointCharpoly_eq_not_areUnitarilySimilarFamily`, `areUnitarilySimilarFamily_iff_jointCharpoly_eq_of_isHyperplaneProjection_isSymm`, `areUnitarilySimilarFamily_iff_jointCharpoly_eq_of_rank_one_isSymm` |

## Formalization Notes

This file documents four statement discrepancies identified when formalizing Kate Howell and
Rongwei Yang, *The Characteristic Polynomial of Projections* (`arXiv:2306.12613v2`,
`main.tex`). All counterexamples and repaired theorems below are
proved in Lean 4 under standard Lean axioms inside `namespace Papers.arxiv_2306_12613`.

---

### 1. Corollary 3.6: Missing Self-Adjointness Hypothesis for Pairs of Involutions

- **Source location**: `main.tex:255` (lines 255–258, `arXiv:2306.12613v2`).
- **Discrepancy**: Corollary 3.6 states that two pairs of involutions $(r_1, r_2)$ and
  $(s_1, s_2)$ ($r_i^2 = s_i^2 = I$) are unitarily equivalent if their multivariable characteristic
  polynomials $Q_r$ and $Q_s$ coincide. The preceding text defines an involution solely by
  $r^2 = I$ and defines $p = \frac{r + I}{2}$; however, $p = \frac{r + I}{2}$ is an orthogonal
  projection ($p^* = p$ and $p^2 = p$) if and only if $r^2 = I$ and $r^* = r$ (equivalently,
  $r^2 = I$ and $r \in U(k)$). For non-self-adjoint involutions, $Q_r = Q_s$ does not imply
  unitary equivalence.
- **Counterexample (`Papers/arxiv_2306_12613/TwoProjections.lean`)**:
  `Papers.arxiv_2306_12613.exists_involutions_jointCharpoly_eq_not_areUnitarilySimilarFamily`
  constructs the $2 \times 2$ complex pairs
  \[
    r_1 = r_2 = \begin{pmatrix} 1 & 0 \\ 0 & -1 \end{pmatrix},
    \qquad
    s_1 = s_2 = \begin{pmatrix} 1 & 1 \\ 0 & -1 \end{pmatrix},
  \]
  which satisfy $r_i^2 = s_i^2 = I_2$ and $Q_r(z) = Q_s(z) = (z_0 + z_1 + z_2)(z_0 - z_1 - z_2)$,
  yet $\mathrm{tr}(r_1^* r_1) = 2 \neq 3 = \mathrm{tr}(s_1^* s_1)$, so $(r_1, r_2)$ and
  $(s_1, s_2)$ are not unitarily equivalent.
- **Repaired statement (`Papers/arxiv_2306_12613/TwoProjections.lean`)**:
  `Papers.arxiv_2306_12613.areUnitarilySimilarFamily_fin_two_iff_jointCharpoly_eq_of_isSelfAdjoint_sq_eq_one`
  (and the equivalent unitary-involution formulation
  `Papers.arxiv_2306_12613.areUnitarilySimilarFamily_fin_two_iff_jointCharpoly_eq_of_unitary_sq_eq_one`)
  proves that two pairs of self-adjoint (or unitary) involutions are unitarily equivalent if and
  only if their multivariable characteristic polynomials coincide.

---

### 2. Theorem 3.7 & Equation (3.2) / Theorem 3.8: Block Entry and Factor Print Slips

- **Source location**: `main.tex:274`, `main.tex:303`, and `main.tex:321`
  (`arXiv:2306.12613v2`).
- **Discrepancy**:
  1. In Theorem 3.7 (`main.tex:274`), the $(2,2)$ block entry of the generic component of $Q$ is printed
     as $H$ rather than $I - H$ (whereas `main.tex:291` immediately below writes the intended $I - H$).
     With $H$ in the $(2,2)$ slot, the resulting $2r \times 2r$ block matrix is not a projection
     whenever $0 < H < I$.
  2. In Equation (3.2) (`main.tex:303`) and Theorem 3.8 (`main.tex:321`), the third linear factor is printed
     as $(z + z_2)^{k_3}$ instead of $(z_0 + z_2)^{k_3}$.
- **Counterexample (`Papers/arxiv_2306_12613/HalmosBlock.lean`)**:
  `Papers.arxiv_2306_12613.exists_posDef_contraction_not_isIdempotentElem_halmosTypoBlockQ`
  shows that for $r = 1$ and $H = [1/5]$ (satisfying $H > 0$ and $I - H > 0$), the $2 \times 2$
  block matrix $\begin{pmatrix} H & \sqrt{H(I-H)} \\ \sqrt{H(I-H)} & H \end{pmatrix}$ fails to be
  idempotent.
- **Repaired statement (`Papers/arxiv_2306_12613/HalmosBlock.lean`, `Papers/arxiv_2306_12613/HalmosCharpoly.lean`)**:
  `Papers.arxiv_2306_12613.halmosBlockQ` and
  `Papers.arxiv_2306_12613.halmos_two_projections_decomposition` establish Theorem 3.7 with
  $I - H$ in the $(2,2)$ block, and `Papers.arxiv_2306_12613.jointCharpoly_halmosCommutingBlock`
  and `Papers.arxiv_2306_12613.jointCharpoly_two_projections_eq` establish Equation (3.2) and
  Theorem 3.8 with $(z_0 + z_2)^{k_3}$.

---

### 3. Section 4.1 Matrix Display & Equation (4.1): Missing Factors of $2$ and $4$

- **Source location**: `main.tex:357` and `main.tex:375`
  (`arXiv:2306.12613v2`).
- **Discrepancy**: On line 351, the Tits representation is defined by
  $\rho(g_i)(e_j) = e_j + 2\alpha_{ij} e_i$ on $\mathbb{C}^n$. In the displayed matrix immediately
  below (`main.tex:357`), the $i$-th row is printed as $(\alpha_{i1}, \alpha_{i2}, \dots, \alpha_{in})$,
  omitting the factor of $2$ on the off-diagonal entries $2\alpha_{ij}$ ($j \neq i$; the diagonal
  entry is $1 + 2\alpha_{ii} = -1 = \alpha_{ii}$). Using the exact operator
  $\rho(g_i)(e_j) = e_j + 2\alpha_{ij} e_i$, one has $\mathrm{tr}(\rho(g_i)) = n - 2$ and
  $\mathrm{tr}(\rho(g_i)\rho(g_j)) = n - 4 + 4\alpha_{ij}^2$, so Lemma 2.2(b) gives
  \[
    \mathrm{tr}(\rho(g_i))\mathrm{tr}(\rho(g_j)) - \mathrm{tr}(\rho(g_i)\rho(g_j))
    = (n - 2)^2 - (n - 4 + 4\alpha_{ij}^2)
    = n^2 - 5n + 8 - 4\alpha_{ij}^2.
  \]
  Equation (4.1) (`main.tex:375`) and the proof of Theorem 4.1 (`main.tex:382`) write
  $n^2 - 5n + 8 - \alpha_{ij}^2$ without the factor of $4$ (matching the missing factor of $2$ in
  the matrix display at `main.tex:357`). Theorem 4.1 itself remains true because $\alpha_{ij} \ge 0$ is
  still uniquely determined by $n^2 - 5n + 8 - 4\alpha_{ij}^2$.
- **Counterexample (`Papers/arxiv_2306_12613/CoxeterHyperplanes.lean`)**:
  `Papers.arxiv_2306_12613.exists_coxeterMatrix_jointCharpolyCoeff_two_ne_paper_eq31`
  evaluates the $z_1 z_2$-coefficient of $q_2(z')$ on the type $A_2$ Coxeter matrix ($n = 2$,
  $m_{12} = 3$, $\alpha_{12} = \cos(\pi/3) = 1/2$), obtaining $1$, whereas the printed formula
  $2^2 - 5(2) + 8 - (1/2)^2$ equals $7/4 \neq 1$.
- **Repaired statement (`Papers/arxiv_2306_12613/CoxeterHyperplanes.lean`)**:
  `Papers.arxiv_2306_12613.jointCharpolyCoeff_two_titsMatrix` establishes the exact formula
  \[
    q_2(z') = \frac{1}{2}(n - 1)(n - 4)\sum_{i=1}^n z_i^2
      + \sum_{i < j} z_i z_j \bigl(n^2 - 5n + 8 - 4\alpha_{ij}^2\bigr),
  \]
  and `Papers.arxiv_2306_12613.eq_and_mulEquiv_of_jointCharpoly_nat_eq` proves Theorem 4.1 from
  it.

---

### 4. Theorem 4.2 & Corollary 4.3: Complex Bargmann-Phase Obstruction over $\mathbb{C}^n$ ($n \ge 3$)

- **Source location**: `main.tex:387` and `main.tex:398` (lines 387–400, `arXiv:2306.12613v2`).
- **Discrepancy**: Theorem 4.2 and Corollary 4.3 state that two linearly independent $n$-tuples of
  orthogonal projections onto hyperplanes (respectively, of rank $1$) in $\mathbb{C}^n$ are
  unitarily equivalent if and only if their multivariable characteristic polynomials coincide. The
  proof constructs an operator $U$ mapping unit normal vectors $e_i \mapsto e'_i$ and asserts that
  $U$ is unitary because $B(e_i, e_j) = -\alpha_{ij} = -\alpha'_{ij} = B(e'_i, e'_j)$, implicitly
  assuming that the standard inner products $\langle e_i, e_j \rangle$ are real (determined up to
  sign by $|\langle e_i, e_j \rangle| = \alpha_{ij}$). Over $\mathbb{C}^n$ for $n \ge 3$, complex
  phases around $3$-cycles (Bargmann invariants $\mathrm{tr}(p_1 p_2 p_3)$) affect unitary
  equivalence while leaving $Q_p$ unchanged: in particular, replacing $p = (p_1, \dots, p_n)$ by
  its entrywise complex conjugate $p' = (\overline{p_1}, \dots, \overline{p_n}) = (p_1^{\mathrm{T}},
  \dots, p_n^{\mathrm{T}})$ preserves $Q_p = Q_{p'}$ and linear independence, yet need not be
  unitarily equivalent when $\mathrm{Im}\,\mathrm{tr}(p_1 p_2 p_3) \neq 0$.
- **Counterexamples (`Papers/arxiv_2306_12613/CoxeterHyperplanes.lean`)**:
  - `Papers.arxiv_2306_12613.exists_rankOneProjections_jointCharpoly_eq_not_areUnitarilySimilarFamily`
    constructs the three unit vectors in $\mathbb{C}^3$
    \[
      e_1 = (1, 0, 0), \qquad
      e_2 = \Bigl(\frac{3}{5}, \frac{4}{5}, 0\Bigr), \qquad
      e_3 = \Bigl(\frac{3}{5}, \frac{12}{25}\mathrm{i}, \frac{16}{25}\Bigr),
    \]
    and their entrywise conjugates $e'_i = \overline{e_i}$. The corresponding rank-$1$ orthogonal
    projections $q_i = e_i e_i^*$ and $q'_i = e'_i (e'_i)^* = q_i^{\mathrm{T}}$ are linearly
    independent in $M_3(\mathbb{C})$ with basis ranges ($\bigvee_i \mathrm{ran}\,q_i = \mathbb{C}^3$,
    $\bigvee_i \mathrm{ran}\,q'_i = \mathbb{C}^3$) and satisfy $Q_q = Q_{q'}$, while
    $\mathrm{tr}(q_1 q_2 q_3) = \frac{81}{625} + \frac{432}{3125}\mathrm{i} \neq
    \frac{81}{625} - \frac{432}{3125}\mathrm{i} = \mathrm{tr}(q'_1 q'_2 q'_3)$, so $q$ and $q'$
    are not unitarily equivalent (disproving Corollary 4.3 over $\mathbb{C}^3$, and also answering
    Problem 5.1(c) negatively).
  - `Papers.arxiv_2306_12613.exists_hyperplaneProjections_jointCharpoly_eq_not_areUnitarilySimilarFamily`
    shows that the complementary hyperplane orthogonal projections $p_i = I_3 - q_i$ and
    $p'_i = I_3 - q'_i$ are likewise linearly independent in $M_3(\mathbb{C})$ with trivial common
    range intersection ($\bigcap_i \mathrm{ran}\,p_i = \{0\}$, $\bigcap_i \mathrm{ran}\,p'_i = \{0\}$,
    so their unit normals form bases of $\mathbb{C}^3$) and identical characteristic polynomials,
    yet are not unitarily equivalent (disproving Theorem 4.2 over $\mathbb{C}^3$).
- **Repaired statements (`Papers/arxiv_2306_12613/CoxeterHyperplanes.lean`)**:
  Under the real-orthogonal hypothesis $(p_i)^{\mathrm{T}} = p_i$ (`(p i).IsSymm`), which
  corresponds to real unit normal vectors (the Coxeter reflection setting of Section 4.1),
  Engel–Schneider–Loewy sign-diagonal rigidity of symmetric matrices with equal principal minors
  recovers the sign-compatible unit normal vectors and establishes both results:
  - `Papers.arxiv_2306_12613.areUnitarilySimilarFamily_iff_jointCharpoly_eq_of_isHyperplaneProjection_isSymm_general`
    and
    `Papers.arxiv_2306_12613.areUnitarilySimilarFamily_iff_jointCharpoly_eq_of_isHyperplaneProjection_isSymm`
    (repaired Theorem 4.2);
  - `Papers.arxiv_2306_12613.areUnitarilySimilarFamily_iff_jointCharpoly_eq_of_rank_one_isSymm_general`
    and
    `Papers.arxiv_2306_12613.areUnitarilySimilarFamily_iff_jointCharpoly_eq_of_rank_one_isSymm`
    (repaired Corollary 4.3).
