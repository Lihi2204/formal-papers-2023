# The Intuitionistic-Like Logic Based on a Poset (`arXiv:2308.11350v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the paper *"The intuitionistic-like logic based on a poset"* by Ivan Chajda
and Helmut Länger (`arXiv:2308.11350v1`).

## Formalization Notes

The following minor statement discrepancies in the compiled LaTeX source
`main.tex` (`arXiv:2308.11350v1`) were encountered during
formalization and repaired with accompanying counterexamples on finite bounded posets from the
paper.

1. **Theorem 3.1(iv), element specialization (`main.tex:121`)**:
   - *Source text*: "$A \le_1 B$ implies $B^0 \le_1 A^0$, in particular $a \le b$ implies
     $b^0 \le a^0$."
   - *Note*: The subscript `1` on the second relation was omitted; as the authors themselves remark
     on `main.tex:207` and demonstrate in Example 3.3 (`Fig2Poset`, `main.tex:259`), $c \le f$
     holds in Fig. 2 while $f^0 = \{a, e\} \not\le \{a, b, d, e\} = c^0$.
   - *Counterexample & repair*: Disproved for `setLE` in
     `Papers.arxiv_2308_11350.not_elemNeg_anti_setLE` (`NegationExamples.lean`), and proved for
     `setLE1` ($a \le b \implies b^0 \le_1 a^0$) in
     `Papers.arxiv_2308_11350.elemNeg_anti_setLE1` (`Negation.lean`).

2. **Theorem 3.4 (`main.tex:264-275`)**:
   - *Source text*: States that on a bounded poset $(P, \le, 0, 1)$ satisfying the ACC,
     $x^0 = \mathrm{Max}\{y \in P \mid L(x, y) = 0\}$ for all $x \in P$ is equivalent to conditions
     (P1) $x^0$ is an antichain, (P2) $L(x, y) = 0$ for all $y \in x^0$, and
     (P3) $\Lambda(x, (L(x, y))^0) =_1 \Lambda(x, y^0)$.
   - *Note*: In the proof of $(2) \Rightarrow (1)$ (`main.tex:284`), when $L(x, y) = 0$, the proof
     writes $L(y, 1) = \Lambda(y, (L(x, y))^0)$, using $0^0 = 1$. Conditions (P1)–(P3) alone do not
     force $0^0 = 1$: on `Fig1Poset`, the constant operator sending every element (and nonempty
     subset) to $\{0\}$ satisfies (P1)–(P3) while $0^0 = \{0\} \ne \{1\}$.
   - *Counterexample & repair*: Disproved without $0^0 = \{1\}$ in
     `Papers.arxiv_2308_11350.not_eq_elemNeg_of_rawNegOperatorConditions`
     (`NegationExamples.lean`), and proved with the boundary condition $0^0 = \{1\}$ included in
     `Papers.arxiv_2308_11350.NegOperatorConditions` via
     `Papers.arxiv_2308_11350.eq_elemNeg_iff_negOperatorConditions` (and for subset operators via
     `Papers.arxiv_2308_11350.eq_elemNeg_of_setNegOperatorConditions`) in `Negation.lean`.

3. **Theorem 4.1(vii) (`main.tex:351`)**:
   - *Source text*: For a bounded poset satisfying the ACC and a nonempty subset $A \subseteq P$,
     "$1 \to A = A$, especially $1 \to a = a$."
   - *Note*: By Definition (I) (`main.tex:310`), $\{1\} \to A = \mathrm{Max}\{y \in P \mid
     L(1, y) \le_1 A\} = \mathrm{Max}\, A$, which equals $A$ if and only if $A$ is an antichain
     (in particular whenever $A = \{a\}$ or $A = c \to d$, the cases used in Remark 5.2 and
     Theorem 5.8). For the nonempty non-antichain $A = \{a, d\}$ in `Fig1Poset`, $\{1\} \to A =
     \{d\} \ne A$.
   - *Counterexample & repair*: Disproved for arbitrary nonempty $A$ in
     `Papers.arxiv_2308_11350.not_setImp_singleton_top_eq_self` (`NegationExamples.lean`), and
     proved in amended form as `Papers.arxiv_2308_11350.setImp_singleton_top_eq_maxSet`
     ($\{1\} \to A = \mathrm{Max}\, A$),
     `Papers.arxiv_2308_11350.setImp_singleton_top_eq_self_iff_isAntichain` ($\{1\} \to A = A
     \iff A$ is an antichain), and `Papers.arxiv_2308_11350.elemImp_top_left` ($1 \to a = \{a\}$)
     in `Implication.lean`.

4. **Example 5.11 (`main.tex:705-710`)**:
   - *Source text*: For the deductive system $D = \{d, e, 1\}$ from Example 5.3 (`Fig4Poset`),
     writes $\Theta(D) = \{a, c\}^2 \cup D^2 \cup \{(x, x) \mid x \in P\}$.
   - *Note*: By Definition 5.9 (`main.tex:673-679`), $\Theta(D)$ is a binary relation on
     $2^P \setminus \{\emptyset\}$, and every nonempty subset $X \subseteq P$ satisfies
     $X \to X = \{1\} \in D$, hence $(X, X) \in \Theta(D)$; the displayed formula describes the
     base-set restriction $\Theta(D) \cap P^2$ considered in Theorem 5.10 (`main.tex:686-687`).
   - *Counterexample & repair*: `Papers.arxiv_2308_11350.not_inducedRel_deductiveSet_subset_singletons`
     exhibits the two-element antichain $X = \{a, b\}$ in `Fig4Poset` with $(X, X) \in \Theta(D)$
     and $X \notin P$, while `Papers.arxiv_2308_11350.Fig4Poset.inducedRel_deductiveSet_singletonNE_iff`
     proves that the restriction $\Theta(D) \cap P^2$ equals
     $\{a, c\}^2 \cup D^2 \cup \{(x, x) \mid x \in P\}$ (`ImplicationExamples.lean`).

## Source & Attribution

- **Title**: *The intuitionistic-like logic based on a poset*
- **Author(s)**: Ivan Chajda, Helmut Länger
- **Copyright**: Copyright © 2023 Ivan Chajda, Helmut Länger (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2308.11350 (`arXiv:2308.11350v1`); arXiv math.LO (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, proposition, lemma, theorem, corollary, remark, and finite-poset example
(Figs. 1–4) from Sections 2–5 of `arXiv:2308.11350v1` is formalized inside
`namespace Papers.arxiv_2308_11350` on Mathlib's `PartialOrder`, `BoundedOrder`, and
`WellFoundedGT` (ascending chain condition) carriers under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`). Four minor statement discrepancies in the preprint are noted and
repaired with compiling counterexamples in `## Formalization Notes`.

## Module Structure

- `Papers/arxiv_2308_11350/Defs.lean`: Section 2 preliminaries — maximal-element operator
  `maxSet`, lower cones `lowerCone` and `setLowerCone`, subset orders `setLE`, `setLE1`, and
  `setEq1`, and relative pseudocomplements `IsRelPseudocomplement` and `IsPseudocomplement`.
- `Papers/arxiv_2308_11350/Negation.lean`: Section 3 unsharp negation `elemNeg` and `setNeg`, all
  parts of Theorem 3.1, and the characterization of unsharp negation in Theorem 3.4.
- `Papers/arxiv_2308_11350/NegationExamples.lean`: Examples 3.2 (Fig. 1) and 3.3 (Fig. 2), plus
  counterexamples for the statement discrepancies in Theorems 3.1(iv), 3.4, and 4.1(vii).
- `Papers/arxiv_2308_11350/Implication.lean`: Section 4 unsharp implication `elemImp`/`setImp` and
  conjunction `elemConj`/`setConj`, adjointness (AD), Modus Ponens, all ten parts of Theorem 4.1,
  and the characterization of unsharp implication in Theorem 4.3.
- `Papers/arxiv_2308_11350/DeductiveSystems.lean`: Section 5 deductive systems `IsDeductiveSystem`,
  Remark 5.2, substitution properties `HasSubstConj` and `HasSubstImp`, Lemma 5.5, Corollary 5.6,
  Proposition 5.7, Theorem 5.8, and Theorem 5.10 on induced relations `inducedRel`.
- `Papers/arxiv_2308_11350/ImplicationExamples.lean`: Examples 4.2 (Fig. 3), 5.3 (Fig. 4), and
  5.11, plus nontrivial equivalence relations on `Fig4Poset` jointly satisfying `HasSubstConj` and
  `HasSubstImp`.
