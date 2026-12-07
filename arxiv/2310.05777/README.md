# Unknown Truths and Unknowable Truths (`arXiv:2310.05777v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`, `module` system) of Jie Fan, *Unknown Truths and Unknowable Truths* (`arXiv:2310.05777v1`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s. All declarations are isolated inside `namespace Papers.arxiv_2310_05777`.

## Formalization Notes

The notes below record discrepancies encountered when formalizing Jie Fan, *Unknown Truths and Unknowable Truths* (`arXiv:2310.05777v1`, `Unknown_Truths_and_Unknowable_Truths.tex`).

### 1. Proposition 10 (Section 3.1, lines 421–428): Vacuity of $\nvDash [U_i p]U_i p$ for atomic $p$

#### Source Location
`arXiv:2310.05777v1`, Section 3.1 (*Similarities*), Proposition 10 ($\vDash [U_i p]\neg U_i p$, and thus $\nvDash [U_i p]U_i p$, lines 421–428; also the Similarities table entry `[U_i p]\neg U_i p` on line 292).

#### Note
The first clause $\vDash [U_i p]\neg U_i p$ holds for every propositional variable $p \in \mathbf{P}$ (`Papers.arxiv_2310_05777.Formula.valid_announce_unknowable_var_neg`). However, because an atomic propositional variable $p \in \mathbf{P}$ already belongs to $\mathbf{EL}$ and satisfies $\mathcal{M}|_p, s \vDash \textit{K}_i p$ in every model $\mathcal{M}$ and state $s$ whenever $\mathcal{M}, s \vDash p$, the formula $U_i p$ is unsatisfiable: $\vDash \neg U_i p$ (`Papers.arxiv_2310_05777.Formula.valid_neg_unknowable_var`). Consequently, for every reflexive model $\mathcal{M}$ and state $s$, the announcement antecedent $\mathcal{M}, s \vDash U_i p$ fails, making $[U_i p]\chi$ vacuously true at every state for every formula $\chi$, including $\chi = U_i p$. Thus $\vDash [U_i p]U_i p$ holds, contradicting the second clause $\nvDash [U_i p]U_i p$ for atomic $p$.

The intended unsuccessfulness and self-refutation phenomenon does hold when $p$ is replaced by a satisfiable unknowable truth, such as the unknown-truth Moore sentence $\bullet_i p$ (giving both $\vDash [\bullet_i p]\neg\bullet_i p$ and $\nvDash [\bullet_i p]\bullet_i p$) or $U_i \bullet_i p$ (giving both $\vDash [U_i \bullet_i p]\neg U_i \bullet_i p$ and $\nvDash [U_i \bullet_i p]U_i \bullet_i p$).

#### Verified Lean Counterexample and Amended Statements
In [`Countermodels.lean`](Papers/arxiv_2310_05777/Countermodels.lean) (all under `namespace Papers.arxiv_2310_05777`):
- **Refutation of the second clause for atomic $p$**:
  - `Formula.valid_neg_unknowable_var`: $\vDash \neg U_i p$.
  - `Formula.valid_announce_unknowable_var_self`: $\vDash [U_i p]U_i p$.
- **First clause (holds for atomic $p$)**:
  - `Formula.valid_announce_unknowable_var_neg`: $\vDash [U_i p]\neg U_i p$.
- **Amended non-vacuous Moore-sentence versions (with satisfiability witnesses `Formula.satisfiable_unknown_var` and `Formula.satisfiable_unknowable_unknown_var`)**:
  - `Formula.valid_announce_unknown_var_neg` ($\vDash [\bullet_i p]\neg \bullet_i p$) and `Formula.not_valid_announce_unknown_var_self` ($\nvDash [\bullet_i p]\bullet_i p$).
  - `Formula.valid_announce_unknowable_unknown_var_neg` ($\vDash [U_i\bullet_i p]\neg U_i\bullet_i p$) and `Formula.not_valid_announce_unknowable_unknown_var_self` ($\nvDash [U_i\bullet_i p]U_i\bullet_i p$).

## Source & Attribution

- **Title**: *Unknown Truths and Unknowable Truths*
- **Author(s)**: Jie Fan
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2310.05777 (`arXiv:2310.05777v1`); arXiv cs.LO (2023)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

The formalization covers all compiled definitions, propositions, remarks, lemmas, and theorems across Sections 2–5 of `arXiv:2310.05777v1` (stopping at `\end{document}` and excluding uncompiled `\weg{...}` comments):

- **Section 2 (`Syntax and Semantics`)** — inductive syntax of $\mathbf{LUT}$ (`Formula`), $\mathbf{EL}$ and $\mathbf{PAL}$ sublanguages (`IsEL`, `IsPAL`), derived operators $\bullet_i \varphi$ and $\langle \psi \rangle \varphi$, relational Kripke frames and models (`Frame`, `Model`), model restriction $\mathcal{M}|_\psi$, satisfaction $\mathcal{M}, s \vDash \varphi$, frame validity, validity over reflexive frames ($\vDash \varphi$), and satisfiability.
- **Section 3 (`Logical properties`)** — every validity and invalidity in the Section 3.1 Similarities table, Propositions 4–17, Remark 8 (transitive and Euclidean frame laws, with nontrivial frame witnesses), explicit 1-, 2-, and 3-state countermodels, and the Proposition 10 atomic-variable analysis and repaired satisfiable Moore-sentence statements (documented in `## Formalization Notes`).
- **Section 4 (`Axiomatization and Soundness`)** — admissible forms $\eta(\sharp)$ (`AdmissibleForm`, Definition 18), Hilbert calculus $\mathbb{LUT}$ (`Formula.Proves`, Definition 19), pointwise admissible-form induction $(\star)$ and universe-polymorphic soundness over all reflexive models and frames (Proposition 20), theories and maximal consistent theories (`IsTheory`, `IsMaximalConsistentTheory`, Definition 21), properties of $s + \varphi$ (`extendTheory`, Proposition 22), and Lindenbaum's Lemma for countable signature types (Lemma 23).
- **Section 5 (`Completeness`)** — canonical model $\mathcal{M}^c$ (`canonicalModel`, Definition 24) with nonemptiness and nontriviality of $S^c$, theory and accessibility properties of $\lambda_i(s)$ (`knowProjection`, Propositions 25–26), size and $U$-depth complexity order (`size`, `uDepth`, `ComplexityLt`, Definition 27 and Proposition 28), the Truth Lemma (Lemma 29), soundness and completeness $\vDash \varphi \iff \vdash \varphi$ (Theorem 30) with arbitrary-universe transfer, and syntactic Fitch's paradox (Proposition 31).

## Section-to-Module Mapping

| Paper Section | Compiled Results Covered | Lean Module |
|:--- |:--- |:--- |
| Section 2 | Definitions 1–3, derived semantics ($\bullet_i$, $\langle \psi \rangle$), validity, satisfiability | [`SyntaxSemantics.lean`](Papers/arxiv_2310_05777/SyntaxSemantics.lean) |
| Section 3 | Similarities validities, Remark 8, Propositions 4–7, 11 ($\bullet_i$), 12 (first), 13, 15–17 | [`LogicalProperties.lean`](Papers/arxiv_2310_05777/LogicalProperties.lean) |
| Section 3 | Propositions 9, 10 (with atomic refutation & repair), 11 ($U_i$), 12 (second), 14, countermodels | [`Countermodels.lean`](Papers/arxiv_2310_05777/Countermodels.lean) |
| Section 4 | Definitions 18–19, Proposition 20 (universe-polymorphic soundness), consistency | [`ProofSystem.lean`](Papers/arxiv_2310_05777/ProofSystem.lean) |
| Section 4 | Definition 21, Proposition 22 ($s + \varphi$), Lemma 23 (Lindenbaum's Lemma) | [`Theories.lean`](Papers/arxiv_2310_05777/Theories.lean) |
| Section 5 | Definitions 24 & 27, Propositions 25–26, 28, 31, Lemma 29 (Truth Lemma), Theorem 30 | [`Completeness.lean`](Papers/arxiv_2310_05777/Completeness.lean) |

## Verification

Build, lint, and audit the paper modules with:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system \
  Papers.arxiv_2310_05777.SyntaxSemantics \
  Papers.arxiv_2310_05777.LogicalProperties \
  Papers.arxiv_2310_05777.Countermodels \
  Papers.arxiv_2310_05777.ProofSystem \
  Papers.arxiv_2310_05777.Theories \
  Papers.arxiv_2310_05777.Completeness
lake exe axioms --module Papers.arxiv_2310_05777.Completeness
```
