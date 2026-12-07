# Formalization of `arXiv:2306.12615`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Yao Ming Chan, *Wedge product matrices and orbits of principal congruence subgroups*
(`arXiv:2306.12615`, `main.tex`).

The notes below record three statement and displayed-formula discrepancies in the compiled preprint
(`arXiv:2306.12615`), each accompanied by its exact source location, mathematical explanation,
compiling Lean counterexamples in `namespace Papers.arxiv_2306_12615` satisfying all standing and
local hypotheses, and sharp amended statements proved under standard Lean axioms.

---

### 1. Determinant-$1$ Condition in Lemma 2.6(2)–(3)

1. **Source location**: Section 2.3, Lemma 2.6 (`main.tex`, lines 919–927, `arXiv:2306.12615`):
   > Let $A, B \in SL_3(\mathfrak{o})$ and $y \in M_{2 \times 2}(\mathfrak{o})$. Then
   > 1. $\Lambda^2(AB) = \Lambda^2(A)\Lambda^2(B)$,
   > 2. $\Lambda^2(\varphi_1(y)) = \varphi_2(y)$,
   > 3. $\Lambda^2(\varphi_2(y)) = \varphi_1(y)$.

2. **Discrepancy and counterexample**: For an arbitrary $2 \times 2$ matrix
   $y = \begin{pmatrix} a & b \\ c & d \end{pmatrix} \in M_{2 \times 2}(R)$ over a commutative ring
   $R$, direct evaluation of the $2 \times 2$ minors gives
   $$\Lambda^2(\varphi_1(y)) = \begin{pmatrix} \det(y) & 0 & 0 \\ 0 & a & b \\ 0 & c & d \end{pmatrix},
     \qquad
     \Lambda^2(\varphi_2(y)) = \begin{pmatrix} a & b & 0 \\ c & d & 0 \\ 0 & 0 & \det(y) \end{pmatrix},$$
   whereas $(\varphi_2(y))_{0,0} = 1$ and $(\varphi_1(y))_{2,2} = 1$. Both equalities therefore hold
   if and only if $\det(y) = 1$. Over $\mathfrak{o} = \mathbb{Z}[\omega]$, both fail on non-singular
   matrices such as $y = 2 I_2$ ($\det(y) = 4$) and on invertible matrices in
   $\mathrm{GL}_2(\mathbb{Z}[\omega])$ with unit determinant $\det(y) \ne 1$ such as
   $y = \mathrm{diag}(\omega, 1)$ ($\det(y) = \omega$). Downstream (Lemma 2.7, line 958; Theorem
   2.11, line 1200), the paper applies Lemma 2.6(2)–(3) exclusively to $y_i^{-1} \in
   \mathrm{SL}_2(\mathfrak{o})$, where $\det(y_i^{-1}) = 1$.

3. **Compiling Lean counterexamples** (`Papers/arxiv_2306_12615/BlockEmbeddings.lean`, inside
   `namespace Papers.arxiv_2306_12615`):
   - `Matrix.erratum_lemma_wedge_two_part_two_false`
   - `Matrix.erratum_lemma_wedge_two_part_three_false`
   - `Matrix.exists_nonsingular_counterexample_lemma_wedge_two`
   - `Matrix.exists_unit_det_counterexample_lemma_wedge_two`

4. **Sharp amended statements** (`Papers/arxiv_2306_12615/BlockEmbeddings.lean`):
   - `Matrix.wedgeTwo_phiOne_eq_phiTwo_iff` and `Matrix.wedgeTwo_phiTwo_eq_phiOne_iff` (necessary
     and sufficient condition `y.det = 1` over any commutative ring $R$)
   - `Matrix.SpecialLinearGroup.wedgeTwo_phiOne` and `Matrix.SpecialLinearGroup.wedgeTwo_phiTwo`
     (unconditional identities for $y \in \mathrm{SL}_2(R)$)

---

### 2. Typographical Determinant Relation $p_2 s_2 - q_2 s_2 = 1$ in Theorem 3.3 (Cases 1–4)

1. **Source location**: Section 3.2, Theorem 3.3 (`main.tex`, Equations (3.4)–(3.7) at lines
   1446, 1460, 1474, and 1488, `arXiv:2306.12615`):
   In all four displayed parameter blocks, the fourth relation in the second row is printed as
   $$p_2 s_2 - q_2 s_2 = 1$$
   in place of the determinant-$1$ relation $p_2 s_2 - q_2 r_2 = 1$ used in the proof on line 1584.

2. **Discrepancy and counterexamples**:
   - *Parameter non-existence when $C_1 \ne 1$*: The printed equation
     $p_2 s_2 - q_2 s_2 = (p_2 - q_2) s_2 = 1$ forces $s_2 \in \mathfrak{o}^\times$. Since
     $s_2 = \alpha^{-1} C_1$ (or $s_2 = \beta C_1$ in Case 4) with $\alpha, \beta \in
     \mathfrak{o}^\times$, this forces $C_1 \in \mathfrak{o}^\times$. Together with `(I2)`
     ($C_1 \equiv 1 \pmod{3\mathfrak{o}}$), modulo-$3\mathfrak{o}$ unit rigidity forces $C_1 = 1$.
     Thus for every admissible invariant 6-tuple in Cases 1–4 with $C_1 \ne 1$ — including Example
     3.2 in Case 1 ($C_1 = -2 - 3\omega$), $(9, 3, 4, 0, 3, 1)$ in Case 2, $(0, 3, 4, 9, 12, 1)$ in
     Case 3, and $(0, 3, 4, 0, 0, 1)$ in Case 4 — no $p_2, q_2 \in \mathfrak{o}$ satisfying
     $p_2 s_2 - q_2 s_2 = 1$ exist.
   - *Conclusion failure even when $C_1 = 1$*: For the admissible Case 4 invariant tuple
     $S = (0, 3, 1, 0, 0, 1)$ and parameters $\alpha = \beta = \gamma = 1$, $r_1 = q_1 = r_3 = q_3 =
     0$, $p_1 = s_1 = p_3 = s_3 = 1$, $r_2 = 3$, $s_2 = 1$, $p_2 = 2$, and $q_2 = 1$, every printed
     relation of Eq. (3.7) holds (including $p_2 s_2 - q_2 s_2 = 1$)
     and $W = \mathrm{diag}(1, 1, 1)\,\varphi_2\begin{pmatrix} 2 & 1 \\ 3 & 1 \end{pmatrix}$ is
     invertible in $\mathrm{GL}_3(\mathfrak{o})$ ($\det W = -1 \in \mathfrak{o}^\times$), yet
     $V = ((W^{-1})_3) = \varphi_2\begin{pmatrix} 2 & 1 \\ 0 & 1 \end{pmatrix}$ gives
     $X = V W = \varphi_2\begin{pmatrix} 7 & 3 \\ 3 & 1 \end{pmatrix}$ with $\det(X) = -2 \ne 1$
     (so $X \notin \Gamma(3)$) and $\mathrm{Inv}(X) = (0, 3, 1, 0, 0, -2) \ne S$.

3. **Compiling Lean counterexamples** (`Papers/arxiv_2306_12615/OrbitExamples.lean`, inside
   `namespace Papers.arxiv_2306_12615`):
   - `Matrix.SpecialLinearGroup.erratum_case_one_to_four_forces_C₁_eq_one`
   - `Matrix.SpecialLinearGroup.erratum_case_one_no_literal_y2_params`
   - `Matrix.SpecialLinearGroup.erratum_case_two_no_literal_y2_params`
   - `Matrix.SpecialLinearGroup.erratum_case_three_no_literal_y2_params`
   - `Matrix.SpecialLinearGroup.erratum_case_four_no_literal_y2_params`
   - `Matrix.SpecialLinearGroup.erratum_case_four_literal_conclusion_false`

4. **Sharp amended statements** (`Papers/arxiv_2306_12615/OrbitRepresentatives.lean`):
   - Universal verification with $p_2 s_2 - q_2 r_2 = 1$:
     `Matrix.SpecialLinearGroup.orbit_representative_case_one`..`four`
   - Unique parameter existence (`∃!`) and standalone representative existence:
     `Matrix.SpecialLinearGroup.existsUnique_case_one_params`..`four_params`,
     `Matrix.SpecialLinearGroup.exists_orbit_representative_case_one`..`four`

---

### 3. Displayed Unipotent Factor Entry in Example 3.2, Eq. (3.21)

1. **Source location**: Section 3.2, Example 3.2 (Eq. (3.21), `main.tex`, lines
   1777–1809, `arXiv:2306.12615`).

2. **Discrepancy and counterexample**: For the concrete matrix
   $$X = \begin{pmatrix}
     -11 - 3\omega & -3 - 3\omega & -3\omega \\
     -24 - 33\omega & -2 - 12\omega & 12 + 3\omega \\
     -3 + 6\omega & -3 & -2 - 3\omega
   \end{pmatrix} \in \Gamma(3)$$
   and the displayed factors $d, y_1, y_2, y_3$, the $(1, 2)$ entry of
   $W = d\,\varphi_1(y_3)\,\varphi_2(y_2)\,\varphi_1(y_1)$ is $8 + 4\omega$ and $W_{2,2} = -2 -
   3\omega$. Line 1781 prints $2 + \omega$ for $V_{1,2}$, which yields $(V W)_{1,2} = (8 + 4\omega)
   + (2 + \omega)(-2 - 3\omega) = 7 - \omega \ne 12 + 3\omega = X_{1,2}$; the entrywise
   modulo-$3\mathfrak{o}$ reduction of $W^{-1}$ has $((W^{-1})_3)_{1,2} = 1 + 2\omega$, which
   recovers $X$ identically. In addition, the displayed factor $y_1$ uses bottom-left entry
   $2 + 3\omega = \frac{1}{2} + \frac{3\sqrt{3}}{2} i$ of complex argument $\arctan(3\sqrt{3}) >
   \pi / 3$ outside the sector $0 \le \arg(z) < \pi / 3$ (whose sector associate is
   $\omega^2(-1 + 2\omega) = 3 + \omega$).

3. **Compiling Lean counterexamples** (`Papers/arxiv_2306_12615/OrbitExamples.lean`, inside
   `namespace Papers.arxiv_2306_12615`):
   - `Matrix.SpecialLinearGroup.erratum_example32_printed_V_ne`
   - `Matrix.SpecialLinearGroup.not_isSectorRep_two_add_three_omega`

4. **Sharp amended statements** (`Papers/arxiv_2306_12615/OrbitExamples.lean`):
   - `Matrix.SpecialLinearGroup.example32Matrix_eq_factorization` (exact factorization with
     $V_{1,2} = 1 + 2\omega$)
   - `Matrix.SpecialLinearGroup.isSectorRep_three_add_omega` and
     `Matrix.SpecialLinearGroup.gammaInftyLeftCoset_example32Matrix_eq_orbitRepresentative`
     (sector representative and equality of $\Gamma_\infty(3)$-orbits)

## Source & Attribution

- **Title**: *Wedge product matrices and orbits of principal congruence subgroups*
- **Author(s)**: Yao Ming Chan
- **Copyright**: Copyright © 2024 Yao Ming Chan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2306.12615 (`arXiv:2306.12615v2`); DOI: https://doi.org/10.1016/j.laa.2024.05.008; Linear Algebra and its Applications
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory contains a Lean 4 formalization of every definition, remark, example,
lemma, proposition, theorem, and corollary of Yao Ming Chan, *Wedge product matrices and orbits of
principal congruence subgroups* (`arXiv:2306.12615`, `main.tex`),
isolated inside `namespace Papers.arxiv_2306_12615` across the modules under
`Papers/arxiv_2306_12615/`.

All statements are formulated on shared `Mathlib`, `TauCeti`, and `PaperLib` algebraic and
matrix-group carriers (`EisensteinInt`, `Matrix (Fin n) (Fin n) R`, `Matrix.SpecialLinearGroup`,
`Matrix.GeneralLinearGroup`, `⋀[R]^2 (Fin 3 → R)`, `Matrix.compound 2`, and `Quotient` by
`QuotientGroup.rightRel`).

## Section-to-Module Mapping

1. **`WedgeMatrix.lean`** (Subsection 2.1, Definition 2.2, Eqs. (2.1)–(2.4), & Remark 2.1;
   Subsection 2.3, Lemma 2.6(1)): Wedge product matrices $\Lambda^1(A) = A$ and $\Lambda^2(A)$ over
   any commutative ring $R$, bridges to `exteriorPower.map 2 A.mulVecLin` on `⋀[R]^2 (Fin 3 → R)`
   and `Matrix.compound 2 A`, and the involutive anti-automorphism $\Upsilon^1(A)$ ("first
   adjugate") with $\Upsilon^1(\Lambda^2(A)) = \mathrm{adj}(A)$ and
   $\Lambda^2(A)\,\Upsilon^1(A) = \Upsilon^1(A)\,\Lambda^2(A) = \det(A)\,I_3$.
2. **`BlockEmbeddings.lean`** (Subsection 2.1, Remark 2.4 & Eq. (2.8); Subsection 2.2; Subsection
   2.3, Lemma 2.6(2)–(3)): $2 \times 2$ block embeddings $\varphi_1, \varphi_2$, the Bump–Hoffstein
   involution ${}^\iota A = J (A^{-1})^{\mathsf{T}} J$ on $\mathrm{GL}_3(R)$ and $\mathrm{SL}_3(R)$
   linked to $\Lambda^2(A)$, $\mathrm{SL}_3(R)$ lifts, the sharp $\det(y) = 1$ criteria and
   $\mathrm{SL}_2(R)$ block-interchange identities for Lemma 2.6(2)–(3), and counterexamples on
   $M_{2 \times 2}(\mathbb{Z}[\omega])$ when $\det(y) \ne 1$.
3. **`EisensteinTransversals.lean`** (Section 1, Eq. (1.1) & Example 1.1; Subsection 2.2, Eq.
   (2.16)): Norm-Euclidean domain structure on `EisensteinInt`, classification of the six units
   $\mathfrak{o}^\times = \{\pm 1, \pm \omega, \pm \omega^2\}$, the canonical sector transversal
   (`IsSectorRep`, `sectorRep`), sector-normalized GCDs (`gcdTwo`, `gcdThree`), modulo-$3\mathfrak{o}$
   coordinate reduction $(-)_3$ (`modThree`) with unit rigidity, and Hermite Normal Form canonical
   residues (`IsCanonicalResidue`, `canonicalResidue`) for $\mathfrak{o} / c\mathfrak{o}$.
4. **`SteinbergReduction.lean`** (Section 1, Eqs. (1.1)–(1.2) & Example 1.1; Subsection 2.3, Lemma
   2.8): General $(n + 1) \times 1$ and $2 \times 1$ PID Steinberg column reduction, the general PID
   transversal $Y(R)$ (`steinbergYOver`) with reduction and bottom-row rigidity over arbitrary
   integral domains/PIDs, the ring embedding $\mathbb{Z}[\omega] \hookrightarrow \mathbb{C}$
   ($\omega \mapsto e^{2\pi i / 3}$) proving
   `IsSectorRep z ↔ z ≠ 0 ∧ 0 ≤ (toComplex z).arg ∧ (toComplex z).arg < Real.pi / 3`, the
   Eisenstein specialization $Y(\mathfrak{o})$ (`steinbergY`), and unique canonical column reduction
   (`steinbergReducer`).
5. **`CongruenceSubgroups.lean`** (Subsection 2.1, Definition 2.1; Subsection 2.2, Eqs. (2.9)–(2.10)
   & (2.17); Subsection 3.1): Principal congruence subgroup $\Gamma(3)$, upper-triangular subgroup,
   $\Gamma_\infty(3)$, diagonal subgroup $D(3)$, modulo-$3\mathfrak{o}$ unipotent transversal $U(3)$,
   and unique right and left Borel factorizations.
6. **`Invariants.lean`** (Subsection 2.1, Definitions 2.3–2.4, Eqs. (2.5)–(2.7), `(I1)`–`(I4)`,
   Proposition 2.2, Theorem 2.3, Remark 2.4): Left-coset orbit space
   $\Gamma_\infty(3) \backslash \Gamma(3)$ (`GammaThreeOrbitSpace`), $\Lambda^1$ and $\Lambda^2$
   invariants $\mathrm{Inv}(A)$ (`orbitInvariants`), invariant conditions `(I1)`–`(I4)`
   (`IsOrbitInvariant`), admissibility of $\mathrm{Inv}(A)$ for $A \in \Gamma(3)$, characterization
   of equal $\Gamma_\infty(3)$-orbits by $\mathrm{Inv}(A) = \mathrm{Inv}(B)$, and injectivity of
   `orbitSpaceInvariants`.
7. **`RightBruhat.lean`** (Subsections 2.2 & 2.3, Definition 2.5, Eqs. (2.11)–(2.15) & (2.18)–(2.23),
   Theorem 2.5, Lemma 2.7, Theorems 2.9–2.11, Corollary 2.12): Partition
   $\mathrm{SL}_3(\mathfrak{o}) = \Delta_{1,0} \sqcup \Delta_{1,1} \sqcup \Delta_2$, right Steinberg
   decomposition existence, non-identity criteria, and uniqueness and disjointness of the right
   $\Gamma_\infty(3)$-coset cell decompositions.
8. **`LeftBruhat.lean`** (Subsection 3.1, Theorem 3.1, Eqs. (3.1)–(3.3), Remark 3.2, Example 3.1):
   Left $\Upsilon^1$-loci, column-to-bottom-row identities, disjoint left Bruhat-like cell
   decompositions of $\mathrm{SL}_3(\mathfrak{o})$, and the worked level-$3$ matrix factorization of
   Example 3.1.
9. **`OrbitWords.lean`** (Subsection 3.2, Eqs. (3.8)–(3.9) & (3.11)–(3.20)): Unit-orbit transversal
   `IsUnitOrbitRep`, entrywise modulo-$3\mathfrak{o}$ matrix reduction `modThreeMatrix`, the word
   $W = d\,\varphi_1(y_3)\,\varphi_2(y_2)\,\varphi_1(y_1)$, the unipotent inverse lift
   $V = ((W^{-1})_3) \in U(3)$, and modulo-$3\mathfrak{o}$ congruence and invariant evaluation for
   $W$.
10. **`OrbitRepresentatives.lean`** (Introduction, `(Cases)`; Subsection 3.2, Theorem 3.3 & Eqs.
    (3.4)–(3.10)): Repaired five-case orbit representative construction (universal parameter
    verification, unique `∃!` parameter existence, and standalone representative existence),
    five-case exhaustiveness, and the explicit bijection `orbitSpaceEquivInvariants` between
    $\Gamma_\infty(3) \backslash \Gamma(3)$ and admissible invariant 6-tuples.
11. **`OrbitExamples.lean`** (Subsection 3.2, Theorem 3.3 & Example 3.2, Eq. (3.21)): Counterexamples
    to the literal printed equation $p_2 s_2 - q_2 s_2 = 1$ in Cases 1–4, formalization of Example
    3.2 with $((W^{-1})_3)_{1,2} = 1 + 2\omega$, and non-real Eisenstein witnesses across all five
    invariant loci.
