# Formalization of *Proofs of valid categorical syllogisms in one diagrammatic and two symbolic axiomatic systems* (`arXiv:2308.12973v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All items below refer to the compiled LaTeX source of Antonielly Garcia Rodrigues and Eduardo Mario Dias, *"Proofs of valid categorical syllogisms in one diagrammatic and two symbolic axiomatic systems"*, `arXiv:2308.12973v1`.

### 1. Transposed Subalternation for Universal Negative Propositions in LC (Section 6.1, p. 12)

- **Compiled source statement**: In Section 6.1 (immediately following the conditional subalternation laws `bc = b, b ≠ ∅ ⊨ bc ≠ ∅` and `bc' = b, b ≠ ∅ ⊨ bc' ≠ ∅`), the text transposes the existential premise `b ≠ ∅` and writes:
  $$b c' = b \;\models\; b \neq \varnothing \;\lor\; b c' \neq \varnothing.$$
- **Note**: Transposing the negative premise `b ≠ ∅` from the antecedent to the consequent negates it to `b = ∅` rather than keeping `b ≠ ∅`. When `b = ∅`, the antecedent `b c' = b` holds (`∅ ∩ c' = ∅`), whereas both disjuncts `b ≠ ∅` and `b c' ≠ ∅` fail.
- **Lean counterexample & amended theorem** (`Papers/arxiv_2308_12973/LeibnizCayleySyllogisms.lean`):
  - Counterexample: `lc_subaltern_EO_transposed_counterexample` exhibits `b = ∅` and `c = ∅` in `Set Unit` satisfying `lcE b c` while falsifying `b ≠ LeibnizCayleyAlgebra.empty ∨ lcO b c`.
  - Amended statement: `lc_subaltern_EO_transposed : lcE b c → b = LeibnizCayleyAlgebra.empty ∨ lcO b c`.

### 2. Bidirectional Derivation Symbol in ML Conditional Subalternation (Section 7.2, p. 17)

- **Compiled source statement**: In Section 7.2, the conditional subalternation laws with inhabited subject are written using the bidirectional derivation symbol (`⫤⊩`):
  $$b \mathrel{\Cap} b,\; b \subseteq c \;\dashv\vdash\; b \mathrel{\Cap} c, \qquad b \mathrel{\Cap} b,\; b \subseteq c' \;\dashv\vdash\; b \mathrel{\Cap} c'.$$
- **Note**: While both forward derivations follow from `(ML5)` (`Darii-1`), neither converse derivation (`b ⋒ c ⊨ b ⋒ b ∧ b ⊆ c` or `b ⋒ c' ⊨ b ⋒ b ∧ b ⊆ c'`) holds in general or in standard power-set models, since partial overlap between `b` and `c` (respectively `c'`) does not entail inclusion of `b` in `c` (respectively `c'`).
- **Lean counterexamples & amended theorems** (`Papers/arxiv_2308_12973/McCollLaddSyllogisms.lean`):
  - Counterexamples: `ml_subaltern_AI_converse_counterexample` takes `b = Set.univ` and `c = {true}` in `Set Bool` (`mlI b c` holds while `mlA b c` fails); `ml_subaltern_EO_converse_counterexample` takes `b = Set.univ` and `c = {false}` in `Set Bool` (`mlO b c` holds while `mlE b c` fails).
  - Amended statements: unidirectional implications `ml_subaltern_AI : mlStar b → mlA b c → mlI b c` and `ml_subaltern_EO : mlStar b → mlE b c → mlO b c`.

### 3. Axiom Requirements for Covariance of Inhabitation in ML (Section 8.1, p. 21, Footnote)

- **Compiled source statement**: In Section 8.1 (footnote on derivations `S1` and `S2`), the text states that proving covariance/monotonicity of inhabitation `S2` (`b ⋒ b, b ⊆ c ⊨ c ⋒ c`) in ML requires `(ML4)` (`b ⊆ c, c ⊆ d ⊨ b ⊆ d`) together with the extra assumption `b ⋒ c ⊨ c ⋓ c`.
- **Note**: Although `b ⋒ c ⊨ c ⋓ c` is indeed unprovable in general `McCollLaddAlgebra`s (`ml_not_provable_conj_self_right`), `S2` holds unconditionally in every `McCollLaddAlgebra` from `(ML1)` and `(ML5)` alone via the two-step chain `b ⋒ b, b ⊆ c ⊢ b ⋒ c ⊢ c ⋒ b` followed by `c ⋒ b, b ⊆ c ⊢ c ⋒ c`, without invoking `(ML4)` or `b ⋒ c ⊨ c ⋓ c`.
- **Lean counterexample & amended theorem** (`Papers/arxiv_2308_12973/SystemHierarchy.lean`):
  - Counterexample: `ml_inhabitation_mono_without_ml4_and_right` constructs a 4-element model on `Fin 4` satisfying `(ML1)`, `(ML5)`, and non-vacuous `S2` (`0 ≠ 1` with `conj 0 0`, `sub 0 1`, `conj 1 1`) in which both `(ML4)` (`sub 2 3 ∧ sub 3 1 ∧ ¬ sub 2 1`) and `b ⋒ c → c ⋓ c` (`conj 1 2 ∧ ¬ conj 2 2`) fail.
  - Amended statement: `ml_inhabitation_mono : mlStar b → mlA b c → mlStar c`.

## Source & Attribution

- **Title**: *Proofs of valid categorical syllogisms in one diagrammatic and two symbolic axiomatic systems*
- **Author(s)**: Antonielly Garcia Rodrigues, Eduardo Mario Dias
- **Copyright**: Copyright © 2023 Antonielly Garcia Rodrigues, Eduardo Mario Dias (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2308.12973 (`arXiv:2308.12973v1`); arXiv cs.LO / math.HO (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers Sections 1–8 of Rodrigues and Dias (`arXiv:2308.12973v1`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), without existential import for universal categorical propositions:

- **Reusable Term-Logic Infrastructure (`PaperLib.Logic.TermLogic`)**:
  - `PaperLib/Logic/TermLogic/BooleanRelations.lean`: Boolean dyadic relations (`BooleanAlgebra.Conjoint`, `BooleanAlgebra.Exhaustive`, `BooleanAlgebra.Exclusionary`), De Morgan's eight categorical relations (`CatI`, `CatE`, `CatO`, `CatA`, `CatOumlaut`, `CatAumlaut`, `CatIumlaut`, `CatEumlaut`), minterm characterizations via `BooleanAlgebra.minterm`, oppositions, converses, contrapositions, complement-free lattice characterizations, and power-set (`Set`) specializations.
  - `PaperLib/Logic/TermLogic/LeibnizCayley.lean`: relational (`LeibnizCayleyRelAlgebra`) and inequality-based (`LeibnizCayleyAlgebra`) term algebras, Boolean and `Set` bridges, equational and syllogistic calculus, and non-Boolean/non-absorptive separation witnesses.
  - `PaperLib/Logic/TermLogic/McCollLadd.lean`: relational McColl–Ladd algebras (`McCollLaddAlgebra`), derived syllogistic calculus, Leibniz–Cayley and Boolean/`Set` bridges, and finite countermodels separating $\mathrm{ML} < \mathrm{LC} < \mathrm{BL}$.
- **Paper Modules (`Papers.arxiv_2308_12973`)**:
  - `Papers/arxiv_2308_12973/EulerDiagrams.lean` (Sections 2, 3, 5, 6.1): single-term categorical relations, algebraic boundaries (`classBoundary`), boundary hexagon of opposition, three-term Euler/Venn zone diagrams (`EulerZone`, `EulerDiagram`), diagram unification, soundness wrt `Set I`, proofs of all 24 classic categorical syllogisms (`Barbara-1` through `Calemos-4`), and replacement/inference rules.
  - `Papers/arxiv_2308_12973/RepresentationsAndTables.lean` (Section 4): all 96 algebraic representations (Table 1a), all 56 single-symbol relational representations (Table 1b), relation-algebraic converses, complement-free sublattice chain and representations (Figure 7 and Table 2), identity/complementarity/monovalent collapse, all 8 variants of the laws of thought (Table 3), and the logical hexagon of opposition without existential import (Figure 8).
  - `Papers/arxiv_2308_12973/LeibnizCayleySyllogisms.lean` (Section 6): `LC` categorical forms (`lcA`, `lcE`, `lcI`, `lcO`, `lcStar`), subalternation and repaired transposed subalternation, proofs of all 24 syllogisms across `LeibnizCayleyAlgebra`, `LeibnizCayleyRelAlgebra`, and exact Table 4 minimal axiom subsets, mutual independence of `(LC1)`–`(LC5)`, and non-derivability of unassumed Boolean principles.
  - `Papers/arxiv_2308_12973/McCollLaddSyllogisms.lean` (Section 7): `ML` categorical forms (`mlA`, `mlE`, `mlI`, `mlO`, `mlStar`), subalternation and unidirectional repair, proofs of all 24 syllogisms across `McCollLaddAlgebra` and exact Table 5 minimal axiom subsets, mutual independence of `(ML1)`–`(ML5)`, and non-derivability of unassumed Boolean principles.
  - `Papers/arxiv_2308_12973/SystemHierarchy.lean` (Section 8): deriving `ML` from `LC` via `(D1)`–`(D2)`, the 14-axiom `BooleanLattice` calculus, deriving `LC` from `BL`, equivalence of Leibniz's *est Ens* system (`LeibnizEnsAlgebra`) with `LC`, strict expressiveness hierarchy $\mathrm{ML} < \mathrm{LC} < \mathrm{BL}$ (Figure 9), and joint non-vacuity on `Set (Fin 3)`.

Three minor statement discrepancies in `arXiv:2308.12973v1` are recorded with compiling Lean counterexamples and amended statements in `## Formalization Notes`.

## Section-to-Module Mapping

| Preprint Section | Lean Module | Key Formalized Results |
|:--- |:--- |:--- |
| Sections 2, 3, 5 | `Papers.arxiv_2308_12973.EulerDiagrams` | Boundary hexagon, `EulerDiagram` soundness, 24 Euler syllogisms, inference rules |
| Section 4 | `Papers.arxiv_2308_12973.RepresentationsAndTables` | Table 1a (96), Table 1b (56), converses, Fig. 7 / Table 2, Table 3, Fig. 8 hexagon |
| Section 6 | `Papers.arxiv_2308_12973.LeibnizCayleySyllogisms` | `LC` forms, Table 4 minimal proofs, 24 `LC` syllogisms, `(LC1)`–`(LC5)` independence |
| Section 7 | `Papers.arxiv_2308_12973.McCollLaddSyllogisms` | `ML` forms, Table 5 minimal proofs, 24 `ML` syllogisms, `(ML1)`–`(ML5)` independence |
| Section 8 | `Papers.arxiv_2308_12973.SystemHierarchy` | `ML` from `LC`, `BooleanLattice`, `LC` from `BL`, *est Ens* equivalence, $\mathrm{ML} < \mathrm{LC} < \mathrm{BL}$ |

## Verification

```bash
lake build --no-ansi -q PaperLib.Logic.TermLogic 'Papers.arxiv_2308_12973'
lake exe runLinter --no-build PaperLib.Logic.TermLogic 'Papers.arxiv_2308_12973'
lake exe module-system PaperLib.Logic.TermLogic 'Papers.arxiv_2308_12973'
lake exe axioms --module 'Papers.arxiv_2308_12973'
```
