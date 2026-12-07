# Research for a Set of Particular Primitive Pythagorean Triples

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Yasushi Ieno's preprint `arXiv:2310.06060v1`, characterizing all positive
primitive Pythagorean triples $(x, y, z)$ with leg difference $y - x = 7$ via second-order linear
recurrences, generalized Pell orbits in $\mathbb{Z}[\sqrt{2}]$, and bidirectional integer sequence
duality, together with Luigi Cimmino's difference-$1$ classification (`arXiv:math/0510417`).

## Formalization Notes

The notes below record typographical and intermediate algebraic discrepancies observed in the compiled
LaTeX source `pythagorean_seven.tex` of Yasushi Ieno, *Research for a set of particular primitive
Pythagorean triples* (`arXiv:2310.06060v1`). None of these slips affect the validity of the
preprint's main classification or bidirectional recurrence results, all of which hold as stated.
Each item below pairs the exact compiled location with a Lean counterexample to the literal
intermediate expression and the amended statement used in the formalization.

1. **Section 1, unnumbered display following Eq. (4) (`pythagorean_seven.tex`, line 130)**
   - *Source text*: Factoring $(a_n^2 - 49)/2 = m(m + 7)$ is written as
     $\left(\frac{\sqrt{a_n^2 - 49} - 7}{2}\right)\left(\frac{\sqrt{a_n^2 - 49} - 7}{2} + 7\right) = m(m + 7)$,
     omitting the factor $2$ before $a_n^2$ under the radical (which is restored five lines later
     on line 135 as $m_n = (\sqrt{2 a_n^2 - 49} - 7)/2$).
   - *Counterexample & repair*: At the initial positive triple $(x, y, z) = (5, 12, 13)$
     (`m = 5`, `a_1 = 13`), `Papers.arxiv_2310_06060.errata_sec1_L130_counterexample` shows that
     the literal left-hand side evaluates to $71/4 \neq 60 = 5 \cdot 12$, while
     `Papers.arxiv_2310_06060.leg_radical_product_eq` and
     `Papers.arxiv_2310_06060.leg_eq_radical_of_sq_add_seven_sq` prove the amended identity with
     $\sqrt{2 a_n^2 - 49}$.

2. **Section 1, Binet cross-term displays (`pythagorean_seven.tex`, lines 153–159 and line 214)**
   - *Source text*: In the square-completion cross term for $(a_0, a_1) = (5, 13)$, line 153 writes
     a leading factor `4` in front of $a x_+^n b x_-^n$ instead of `8` (each summand inside the
     square on line 151 carries an extra $1/\sqrt{2}$ relative to $a$ and $b$, so $4(\sqrt{2} a)(\sqrt{2} b) = 8 a b$),
     and lines 155 and 159 omit parentheses in `25 A^2 + 4B` and `25 A^2 - 4` instead of
     $25(A^2 + 4B)$ and $25(A^2 - 4)$. In the analogous display on line 214 for $(a_0, a_1) = (5, 17)$,
     `(5A - 26)^2` is also retained from the $a_1 = 13$ case instead of $(5A - 34)^2$. The roots
     derived immediately afterwards on lines 161 ($A = 6, 226/49$) and 216 ($A = 6, 386/49$) come
     from the parenthesized expressions with $(5A - 26)^2$ and $(5A - 34)^2$ respectively.
   - *Counterexamples & repair*: `Papers.arxiv_2310_06060.errata_sec1_L153_counterexample`,
     `Papers.arxiv_2310_06060.errata_sec1_L159_counterexample`, and
     `Papers.arxiv_2310_06060.errata_sec1_L214_counterexample` verify that the literal expressions
     do not evaluate to $49$ at $(A, B) = (6, -1)$ or $(386/49, -1)$, whereas
     `Papers.arxiv_2310_06060.eight_mul_binet_cross_term`,
     `Papers.arxiv_2310_06060.param_A_eq_iff_thirteen`, and
     `Papers.arxiv_2310_06060.param_A_eq_iff_seventeen` prove the exact cross-term identity and
     its parameter solutions $A \in \{6, 226/49\}$ and $A \in \{6, 386/49\}$.

3. **Section 2, odd-leg relation (`pythagorean_seven.tex`, line 253)**
   - *Source text*: In the second parity case ($m$ odd, $m + 7 = 2 r s$), line 253 writes
     `m = r^2 - s^2 = 2rs + 7` alongside `m + 7 = 2rs = r^2 - s^2 + 7`, writing `+ 7` instead of
     `- 7` in $m = 2 r s - 7$.
   - *Counterexample & repair*: At $(r, s, m) = (3, 2, 5)$ for $(5, 12, 13)$,
     `Papers.arxiv_2310_06060.errata_sec2_L253_counterexample` witnesses $5 = 3^2 - 2^2 = 2\cdot 3\cdot 2 - 7 \neq 2\cdot 3\cdot 2 + 7$,
     and `Papers.arxiv_2310_06060.IsDiffSevenPrimitiveTriple.exists_euclid_cases` proves both
     parity cases with $r^2 - s^2 - 2 r s = -7$ when $m$ is odd.

4. **Section 2, equation-number and sign assignment after Eqs. (15)–(16) (`pythagorean_seven.tex`, line 320)**
   - *Source text*: After displaying $p_k^2 - 2 q_k^2 = 7(-1)^k$ (Eq. (15)) and
     $p_k^2 - 2 q_k^2 = -7(-1)^k$ (Eq. (16)), line 320 states that any $(p_k, q_k)$ of `(12)`
     (intending Eq. (13)) fulfills `(16)` and that of `(13)` (intending Eq. (14)) fulfills `(15)`.
     Even after shifting `(12)`/`(13)` to `(13)`/`(14)`, the signs `(15)` and `(16)` are transposed:
     Eq. (13) has $(p_1, q_1) = (1, 2)$ with $1^2 - 2\cdot 2^2 = -7 = 7(-1)^1$ (Eq. (15)), while
     Eq. (14) has $(p_1, q_1) = (3, 1)$ with $3^2 - 2\cdot 1^2 = 7 = -7(-1)^1$ (Eq. (16)).
   - *Counterexample & repair*: `Papers.arxiv_2310_06060.errata_sec2_L320_counterexample`
     disproves the swapped sign assignment at $k = 1$, and
     `Papers.arxiv_2310_06060.paramPA_sq_sub_two_paramQA_sq` and
     `Papers.arxiv_2310_06060.paramPB_sq_sub_two_paramQB_sq` establish Eqs. (15) and (16) for all
     $k \in \mathbb{Z}$.

5. **Section 2, fundamental-domain candidate list and mixed-sign bound (`pythagorean_seven.tex`, lines 351 and 373)**
   - *Source text*: On line 351, the five positive integer expressions $p + \sqrt{2} q$ ($p$ odd) in
     $[1 + \sqrt{2}, 3 + 2\sqrt{2}]$ list $3 + 2\sqrt{2}$ twice instead of $1 + 3\sqrt{2}$
     (since $1 + 3\sqrt{2} \approx 5.243 < 5.828 \approx 3 + 2\sqrt{2}$, $(p, q) = (1, 3)$ is the
     fifth candidate, with $1^2 - 2\cdot 3^2 = -17 \neq \pm 7$). On line 373 (`p < 0, q > 0`),
     after writing $p + \sqrt{2} q = \sqrt{|p|^2 \pm 7} - |p|$ on line 371, the calculation copies
     $\sqrt{2|p|^2 + 7} - \sqrt{2}|p|$ from line 367 instead of $\sqrt{|p|^2 + 7} - |p|$.
   - *Counterexamples & repair*: `Papers.arxiv_2310_06060.errata_sec2_L351_fifth_candidate` and
     `Papers.arxiv_2310_06060.mem_fundamental_candidates_of_pos_quadrant` verify the exact
     five-element candidate set $\{(1, 1), (3, 1), (1, 2), (3, 2), (1, 3)\}$;
     `Papers.arxiv_2310_06060.errata_sec2_L373_counterexample` shows that at $(p, q) = (-1, 2)$
     (where $(-1)^2 - 2\cdot 2^2 = -7$ and $-1 + 2\sqrt{2} > 0$), $-1 + 2\sqrt{2} \neq \sqrt{2|-1|^2 + 7} - \sqrt{2}|-1| = 3 - \sqrt{2}$;
     and `Papers.arxiv_2310_06060.upper_bound_of_neg_pos_quadrant` proves the sharp bound
     $p + \sqrt{2} q \le 2\sqrt{2} - 1 < 1 + \sqrt{2}$ excluding that quadrant.

6. **Section 2, parameter shift for the second family (`pythagorean_seven.tex`, line 427) and Section 3, intermediate sign before Eq. (24) (`pythagorean_seven.tex`, line 544)**
   - *Source text*: On line 427, for the second family (`a_1 = 17`), `r_k = s_k` is written in
     place of $s_k = r_{k-1}$ (analogous to line 399). On line 544, expanding
     $(-1 + \sqrt{2})(p_k + q_k\sqrt{2})$ writes $(2 q_k - p_k) - \sqrt{2}(p_k - q_k)$ with a minus
     sign before $\sqrt{2}$, before stating the intended formulas $p_{k-1} = 2 q_k - p_k$ and
     $q_{k-1} = p_k - q_k$ in Eq. (24) on line 546.
   - *Counterexamples & repair*: `Papers.arxiv_2310_06060.errata_sec2_L427_counterexample` shows
     $r_1 = 4 \neq 1 = s_1$ while `Papers.arxiv_2310_06060.paramSB_eq_paramRB_sub_one` proves
     $s_k = r_{k-1}$ for all $k \in \mathbb{Z}$; similarly,
     `Papers.arxiv_2310_06060.errata_sec3_L544_counterexample` disproves the minus sign on line
     544 at $k = 1$, and `Papers.arxiv_2310_06060.paramPA_sub_one` / `paramQA_sub_one` prove
     Eq. (24) for all $k \in \mathbb{Z}$.

## Source & Attribution

- **Title**: *Research for a set of particular primitive Pythagorean triples*
- **Author(s)**: Yasushi Ieno
- **Copyright**: Copyright © 2022 Yasushi Ieno (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2310.06060 (`arXiv:2310.06060v1`); arXiv math.GM (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, theorems, derivations, and numerical table entries in `arXiv:2310.06060v1`
(`pythagorean_seven.tex`, Sections 0–3 and Figures 1–5), as well as Cimmino's cited classification
for $y - x = 1$ (`arXiv:math/0510417`), are proved in Lean 4 under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorems and zero
conditional conjecture or preprint hypotheses. Minor typographical slips in intermediate algebraic
displays of `pythagorean_seven.tex` are documented with compiling counterexamples and adjusted formulations
in `## Formalization Notes`.

## Module Map

- [`Defs.lean`](Papers/arxiv_2310_06060/Defs.lean): Canonical predicates (`IsDiffSevenPrimitiveTriple`,
  `IsDiffOnePrimitiveTriple`, `IsVirtualDiffTriple`) built on
  `PythagoreanTriple.IsPosPrimitive`, the second-order `LinearRecurrence ℤ`
  $u_{n+2} = 6 u_{n+1} - u_n$, forward and bidirectional sequences (`seqA`, `seqB`, `cimminoSeq`,
  `biSeqA`, `biSeqB`, `biCimminoSeq`), and `ℤ√2` unit/seed orbits (`pellUnit`, `realEmbed`,
  `zsqrtdA`, `zsqrtdB`, `zsqrtdCimmino`).
- [`RecurrencePrediction.lean`](Papers/arxiv_2310_06060/RecurrencePrediction.lean): Section 1 (Eqs. (1)–(9)) — minimality
  of $(5, 12, 13)$ in $S_7$, characteristic roots and Binet linear systems, the leg-discriminant
  identity $2 a_n^2 - 49 = d_n^2$, square-completion determination of $B = -1$ and
  $A \in \{6, 226/49\}$ / $\{6, 386/49\}$, rejection of the fractional branches ($a_2 = 2693/49$
  and $a_2 = 309533/2401$), strict monotonicity ($17 \notin \mathrm{range}(\mathrm{seqA})$), and
  radical identities (7) and (9).
- [`PellParametrization.lean`](Papers/arxiv_2310_06060/PellParametrization.lean): Section 2 (Eqs. (10)–(23)) — Euclid
  parametrization bridge to $p^2 - 2 q^2 = \pm 7$ (`Pell.IsGenPellSolution 2 (±7)`), automatic
  coprimality and parity from the squarefreeness of $7$, unit scaling by powers of $1 + \sqrt{2}$,
  exhaustive five-quadrant fundamental-domain analysis on $[1 + \sqrt{2}, 3 + 2\sqrt{2}]$, closed
  radical formulas (20)–(21), shift relation $s_k = r_{k-1}$, Pell recurrences, and the main
  disjoint-union classification theorem (`isDiffSevenPrimitiveTriple_iff_mem_orbits`,
  `diffSevenHypotenuseSet_eq_union`, `disjoint_seqA_seqB_sets`).
- [`BidirectionalExpansion.lean`](Papers/arxiv_2310_06060/BidirectionalExpansion.lean): Section 3, Section 0 background,
  and Figures 1–5 (Eqs. (24)–(25)) — backward `ℤ√2` recurrence $p_{k-1} = 2 q_k - p_k$,
  $q_{k-1} = p_k - q_k$, reversed recurrence $u_{n-1} = 6 u_n - u_{n+1}$, bidirectional duality
  `biSeqA (-n) = biSeqB n`, single-sequence bijective enumeration over $\mathbb{Z} \setminus \{0\}$
  (`diffSevenHypotenuseSet_eq_biSeqA`, `biSeqA_bijOn_diffSevenHypotenuseSet`), an unconditional
  proof of Cimmino's difference-$1$ theorem and its bidirectional symmetry
  `biCimminoSeq (-n) = biCimminoSeq (n - 1)`, and verification of Figures 1–5 for $-4 \le n \le 4$.
