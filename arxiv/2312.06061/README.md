# Loops with Universal and Semi-Universal Flexibility (`arXiv:2312.06061v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Riley Britten, Michael Kinyon, Kenneth Kunen, and J. D. Phillips,
*Loops with universal and semi-universal flexibility* (`arXiv:2312.06061v1`), verified under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record mathematical discrepancies identified in the compiled LaTeX source of
Riley Britten, Michael Kinyon, Kenneth Kunen, and J. D. Phillips, *Loops with universal and
semi-universal flexibility*, `arXiv:2312.06061v1` (`main.tex`),
together with Lean 4 counterexamples and amended formulations.

### 1. Left/Right Swap in Lemma 4.1

- **Source location**: `main.tex` (`arXiv:2312.06061v1`),
  Section 4, Lemma 4.1 (lines 406--412).
- **Description**: Lemma 4.1 states:
  1. A loop satisfies `(11)` ($x \cdot v(y \cdot vx) = (x \cdot vy) \cdot vx$)
     if and only if it is a left SUF LIP loop.
  2. A loop satisfies `(13)` ($xu \cdot (yu \cdot x) = (xu \cdot y)u \cdot x$)
     if and only if it is a right SUF RIP loop.

  In fact, the left and right labels are swapped between parts (1) and (2), as seen from the
  derivation immediately preceding Lemma 4.1 (lines 391--400):
  - Substituting $v \mapsto v^{-1}$ into the right-SUF identity `(4)` in
    the presence of LIP yields `(11)`, so `(11)` characterizes **right**
    SUF LIP loops.
  - Substituting $u \mapsto u^{-1}$ into the left-SUF identity `(6)` in
    the presence of RIP yields `(13)`, so `(13)` characterizes **left**
    SUF RIP loops.
- **Lean 4 counterexamples (`Papers/arxiv_2312_06061/UFIPMoufang.lean`)**:
  - `Papers.arxiv_2312_06061.leftSUFLoop6_counterexample_lem_equiv1_part1` proves that the
    6-element loop `LeftSUFLoop6` (`Table 1`) is left SUF and satisfies LIP, yet fails
    `(11)`.
  - `Papers.arxiv_2312_06061.leftSUFLoop6_op_counterexample_lem_equiv1_part2` proves that its
    opposite loop `MulOpposite LeftSUFLoop6` is right SUF and satisfies RIP, yet fails
    `(13)`.
- **Amended statements (`Papers/arxiv_2312_06061/UFIPMoufang.lean`)**:
  - `Papers.arxiv_2312_06061.ipHFlex1_iff_isRightSUF_and_lip`:
    `HasIPHFlex1 L ↔ IsRightSUF L ∧ HasLeftInverseProperty L`.
  - `Papers.arxiv_2312_06061.ipHFlex2_iff_isLeftSUF_and_rip`:
    `HasIPHFlex2 L ↔ IsLeftSUF L ∧ HasRightInverseProperty L`.

### 2. Cocycle Twist Exponent in Example 5.2

- **Source location**: `main.tex` (`arXiv:2312.06061v1`),
  Section 5, Example 5.2 (lines 534--545).
- **Description**: Example 5.2 defines a multiplication on $W := V \oplus (V \wedge V)$ by
  \[
    (x, \omega) \cdot (y, \eta):= (x + y,\ \omega + \phi_{-x}(\eta) + \phi_{-2x}(x \wedge y))
  \]
  and states both that $(W, \cdot)$ is a universally flexible loop and that $(W, \cdot)$ does not,
  in general, have the AAIP. With the factor $\phi_{-2x}(x \wedge y)$, comparing
  $((x, 0) \cdot (y, 0)) \cdot (x, 0)$ with $(x, 0) \cdot ((y, 0) \cdot (x, 0))$ gives second
  coordinates $\phi_{-2x}(x \wedge y) - \phi_{-2x - 2y}(x \wedge y)$ and
  $\phi_{-2x}(x \wedge y) - \phi_{-x - 2y}(x \wedge y)$, respectively. Whenever $V$ contains
  vectors $x, y$ with $x \wedge y \neq 0$ and $\phi_{-2x - 2y}(x \wedge y) \neq \phi_{-x - 2y}(x \wedge y)$,
  the loop $(W, \cdot)$ fails flexibility and therefore is not universally flexible.
- **Lean 4 counterexamples (`Papers/arxiv_2312_06061/MiddleBolExamples.lean`)**:
  - `Papers.arxiv_2312_06061.WedgeExtLoopRaw.not_isFlexible_real` and
    `Papers.arxiv_2312_06061.WedgeExtLoopRaw.not_isUniversallyFlexible_real` instantiate
    $V = \mathbb{R} \times \mathbb{R}$ over $\mathbb{R}$ with $\phi_x = e^{x_1} \mathrm{id}$
    and prove that `WedgeExtLoopRaw` (using $\phi_{-2x}(x \wedge y)$) is a valid loop that fails
    flexibility and universal flexibility.
- **Exponent-adjusted construction (`Papers/arxiv_2312_06061/MiddleBolExamples.lean`)**:
  - Replacing $\phi_{-2x}(x \wedge y)$ by $\phi_{-x}(x \wedge y)$ yields the loop
    `WedgeExtLoop K V φ`, which `Papers.arxiv_2312_06061.WedgeExtLoop.isUniversallyFlexible`
    proves is universally flexible for every module $V$ over a commutative ring $K$ and every
    homomorphism $\phi : (V, +) \to \mathrm{Aut}(V \wedge V)$. However,
    `Papers.arxiv_2312_06061.WedgeExtLoop.hasAAIP` and
    `Papers.arxiv_2312_06061.WedgeExtLoop.isMiddleBol` prove that `WedgeExtLoop K V φ`
    always satisfies the AAIP and the middle Bol identity (since $(-y) \wedge (-x) = -(x \wedge y)$
    matches the $\phi$-twists on both sides), so this `-x` adjustment does not realize Example 5.2's
    non-AAIP claim. The separation between universally flexible loops and AAIP / middle Bol loops
    is instead established unconditionally by Example 5.3 (`UFLoop32.isUniversallyFlexible` and
    `UFLoop32.not_hasAAIP`).

## Source & Attribution

- **Title**: *Loops with universal and semi-universal flexibility*
- **Author(s)**: Riley Britten, Michael Kinyon, Kenneth Kunen, J. D. Phillips
- **Copyright**: Copyright © 2023 Riley Britten, Michael Kinyon, Kenneth Kunen, J. D. Phillips (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2312.06061 (`arXiv:2312.06061v1`); arXiv math.GR (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Verification

All formalizable definitions, lemmas, theorems, corollaries, finite separating loops,
constructions, and problem implications in Sections 2--7 of `arXiv:2312.06061v1` are formalized
and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Universally flexible IP loops are Moufang (`Theorem 2.2`, Section 4)**: proved via the
  inverse-property universal flexibility equations and permutation-commutator identities.
- **Semi-universally flexible IP loops are diassociative (`Theorem 2.3` / `Corollary 6.8`)**:
  proved by establishing that every SUF IP loop satisfies the stepping-up property (`Lemma 6.7`)
  via the 12-equation reduction, and that every stepping-up loop is diassociative (`Lemma 6.6`)
  by induction on word length.
- **Separating examples and source discrepancies**: all finite Cayley-table loops (`Table 1`,
  `Table 2`, `Table 3`) and the exterior-power loop construction (`Example 5.2`) are formally
  verified. Two statement/formula discrepancies in `arXiv:2312.06061v1` (`Lemma 4.1` left/right
  swap and the `-2x` exponent / non-AAIP claim in `Example 5.2`) are documented with compiling
  Lean counterexamples and verified properties in [Formalization Notes](#formalization-notes), while
  `Example 5.3` (`UFLoop32`) unconditionally separates universal flexibility from AAIP and middle
  Bol.

## Section-to-Module Map

| Source section | Lean module | Main formalized items |
|:--- |:--- |:--- |
| Section 2, Section 3 | [`LeftSUF.lean`](Papers/arxiv_2312_06061/LeftSUF.lean) | Left-SUF identity `(8)`, `Lemma 3.1`, `Lemma 3.2`, `Theorem 3.3` (power-associativity of left SUF loops), fivefold equivalence `(10)`, `Theorem 3.4` (`x^m y · x^n = x^m · y x^n`), `Table 1` (`LeftSUFLoop6` simplicity, trivial nuclei, 2-element subloops, LIP, LALT, automorphisms `R(x)L(x)⁻¹`). |
| Section 2 (`Theorem 2.2`), Section 4 | [`UFIPMoufang.lean`](Papers/arxiv_2312_06061/UFIPMoufang.lean) | Repaired `Lemma 4.1` (`ipHFlex1_iff_isRightSUF_and_lip`, `ipHFlex2_iff_isLeftSUF_and_rip`) with counterexamples on `LeftSUFLoop6` and `MulOpposite LeftSUFLoop6`, `Lemma 4.2` (`suf_ip_isAlternative`), `Lemma 4.3` (`ipUFlex_iff_isUniversallyFlexible_and_ip`, `ipUFlex2_iff_isUniversallyFlexible_and_ip`), `Theorem 2.2` (`universallyFlexible_ip_isMoufang`). |
| Section 5, Section 7 | [`MiddleBolExamples.lean`](Papers/arxiv_2312_06061/MiddleBolExamples.lean) | `Example 5.1` / `Table 2` (`MiddleBolLoop16` flexible middle Bol loop with non-flexible middle Bol right isotope), `Example 5.2` (`WedgeExtLoopRaw` counterexample for `-2x`; `WedgeExtLoop` UF, AAIP, and middle Bol for `-x`), `Example 5.3` / `Table 3` (`UFLoop32` commutative UF non-AAIP loop, two principal isotope classes, minimal non-middle-Bol subloops/quotients, universal SAIP), `Section 7` (`problem1_implies_problem2`). |
| Section 6 (lines 603--743) | [`SteppingUp.lean`](Papers/arxiv_2312_06061/SteppingUp.lean) | Associating products `A(x_1, ..., x_n)` (`Definition 6.1`), bounded diassociativity `H(n)` (`Definition 6.2`, `Lemma 6.3`), strongly associating triples `SA(x, y, z)` (`Definition 6.4`), stepping-up loops (`Definition 6.5`, `IsMoufang.isSteppingUp`), and `Lemma 6.6` (`IsSteppingUp.isDiassociative`). |
| Section 2 (`Theorem 2.3`), Section 6 (lines 745--982) | [`SUFIPDiassoc.lean`](Papers/arxiv_2312_06061/SUFIPDiassoc.lean) | `Lemma 6.7` (`suf_ip_isSteppingUp` via the 12-equation reduction `(sa:1)`--`(sa:12)`) and `Theorem 2.3` / `Corollary 6.8` (`suf_ip_isDiassociative`). |
