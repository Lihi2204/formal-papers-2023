# Hoare-Like Triples and Kleene Algebras with Top and Tests (`arXiv:2312.09662`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Lena Verscht and Benjamin Kaminski, *"Hoare-Like Triples and Kleene
Algebras with Top and Tests: Towards a Holistic Perspective on Hoare Logic, Incorrectness Logic,
and Beyond"* (`arXiv:2312.09662`). All declarations live under `namespace Papers.arxiv_2312_09662`
and are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), building on Mathlib's `SetRel` (`Mathlib.Basic.Rel`), `GaloisConnection`
(`Mathlib.Order.GaloisConnection.Defs`), `BooleanAlgebra`, and `KleeneAlgebra`
(`Mathlib.Algebra.Order.Kleene`).

## Source & Attribution

- **Title**: *Hoare-Like Triples and Kleene Algebras with Top and Tests: Towards a Holistic Perspective on Hoare Logic, Incorrectness Logic, and Beyond*
- **Author(s)**: Lena Verscht, Benjamin Kaminski
- **Copyright**: Copyright © 2023 Lena Verscht, Benjamin Kaminski (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2312.09662 (`arXiv:2312.09662v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Modules and Main Results

| Module | Contents | Key declarations |
| :--- | :--- | :--- |
| `Papers.arxiv_2312_09662.Transformers` | Eight relational predicate transformers on `SetRel α α`, Galois connections (`†`) and (`‡`), complement dualities, adjoint non-existence, and program-class collapses (`main.tex:192-396, 436-440`) | `dwlp`, `awp`, `dwp`, `awlp`, `asp`, `dslp`, `dsp`, `aslp`, `gc_asp_dwlp`, `gc_awp_dslp`, `not_exists_rightAdjoint_dwp`, `not_exists_leftAdjoint_dwp`, `not_exists_rightAdjoint_awlp`, `not_exists_leftAdjoint_awlp`, `dwp_eq_awp_of_isDeterministic`, `dslp_eq_aslp_of_isReversible`, `wp_graph_eq_preimage`, `sp_graph_equiv_eq_image` |
| `Papers.arxiv_2312_09662.Triples` | Canonical, completive, and nondeterministic triple exegeses, all six arrows of Figure 1 (`main.tex:221-261`), 8-to-6 and 16-to-14 landscape classifications (`main.tex:321, 436`), path existence (`main.tex:447`), and login examples (`main.tex:169-214`) | `PartialCorrectness`, `AngelicTotalCorrectness`, `DemonicTotalCorrectness`, `Incorrectness`, `PartialIncorrectness`, `AngelicPartialCorrectness`, `AngelicPartialIncorrectness`, `ExegesisV`, `ExegesisVI`, `PathExists`, `contrapositive_dwlpLB_awpUB`, `partialCorrectness_iff_partialIncorrectness_compl`, `figure1_exegeses_collapse_to_six`, `exegesis16_equiv_iff_classId_eq`, `pathExists_iff_awp_inter_nonempty`, `loginProgram_examples` |
| `Papers.arxiv_2312_09662.TopKAT` | Abstract `KAT` and `TopKAT` classes extending Mathlib's `KleeneAlgebra`, concrete relational model `RelTopKAT α`, and TopKAT equation characterizations for all triples (`main.tex:356-450`) | `KAT`, `TopKAT`, `RelTopKAT`, `RelTopKAT.instKleeneAlgebra`, `RelTopKAT.instTopKAT`, `top_bpc_eq_top_bp_iff_partialCorrectness`, `top_bpc_eq_top_c_iff_incorrectness`, `bpc_top_eq_b_top_iff_angelicTotalCorrectness`, `bpc_top_eq_pc_top_iff_partialIncorrectness`, `compl_b_p_compl_c_top_eq_compl_b_top_iff_exegesisV`, `top_compl_b_p_compl_c_eq_top_compl_c_iff_exegesisVI`, `top_bpc_eq_top_pc_iff_angelicPartialIncorrectness`, `bpc_top_eq_bp_top_iff_angelicPartialCorrectness`, `bpc_ne_zero_iff_awp_inter_nonempty` |
| `Papers.arxiv_2312_09662.Inexpressibility` | Two-sorted `KAT`/`TopKAT` syntax and inexpressibility results (`main.tex:359, 381, 394-396`) | `TestExpr`, `KATExpr`, `TopKATExpr`, `evalKAT`, `evalTopKAT`, `incorrectness_inexpressible_in_KAT`, `angelicTotalCorrectness_inexpressible_in_KAT`, `demonicTotalCorrectness_inexpressible_in_KAT`, `demonicTotalCorrectnessDiv_inexpressible_in_relTopKAT`, `angelicTotalCorrectnessDiv_iff_topKAT` |

### Highlights

- **Novel TopKAT characterization of angelic total correctness** (`main.tex:399-410`, boxed equation):
  `bpc_top_eq_b_top_iff_angelicTotalCorrectness` proves
  `test b * p * test c * ⊤ = test b * ⊤ ↔ AngelicTotalCorrectness b p.toRel c` in `RelTopKAT α`
  (and `angelicTotalCorrectness_iff_topKATExpr` / `angelicTotalCorrectnessDiv_iff_topKAT` lift
  this to syntactic `TopKATExpr` and explicit-nontermination programs).
- **Complete resolution of the Section 5 conjecture** (`main.tex:436`):
  `exegesis16_equiv_iff_classId_eq` proves that on every nontrivial state space `α`, the 16
  nondeterministic triple exegeses collapse via the two Galois connections (`†`) and (`‡`) to
  exact 14 pairwise non-equivalent classes, and `not_exists_{left,right}Adjoint_{dwp,awlp,dsp,aslp}`
  confirm that none of the remaining four transformers admits a left or right adjoint in general.
- **Unconditional inexpressibility proofs under standard Lean axioms** (`main.tex:381, 394-395`):
  using shift-relation invariants on `(ℕ, succ)` vs. `(ℤ, succ)` and `(ℕ, pred)` vs. `(ℤ, pred)`,
  `incorrectness_inexpressible_in_KAT`, `angelicTotalCorrectness_inexpressible_in_KAT`, and
  `demonicTotalCorrectness_inexpressible_in_KAT` show that no family of `KAT` equations
  characterizes incorrectness or total correctness across relational models; using `DivProgram α`
  (`SetRel α (Option α)`), `demonicTotalCorrectnessDiv_inexpressible_in_relTopKAT` shows that
  forgetting nonterminating runs collapses `skip` and `skip [] diverge` to the same terminating
  relation.

## Formalization Notes

Two statement discrepancies in the source preprint (`arXiv:2312.09662`, `main.tex`) were
identified during formalization, verified with compiling counterexamples under standard Lean
axioms, and formalized in their exact repaired forms:

1. **Swapped equation-to-exegesis pairing (`main.tex:429-430`)**:
   The text lists the two TopKAT equations `⊤ b p c = ⊤ p c` and `b p c ⊤ = b p ⊤` and states that
   they express *"the angelic variants of partial correctness and incorrectness, respectively."*
   In the relational TopKAT model, prepending `⊤` compares codomains whereas postpending `⊤`
   compares domains, so the pairing is reversed and both correspond to *partial* (liberal)
   variants:
   - `top_bpc_eq_top_pc_iff_angelicPartialIncorrectness`:
     `⊤ * test b * p * test c = ⊤ * p * test c ↔ AngelicPartialIncorrectness b p.toRel c`
     (`c ⊆ aslp p.toRel b`).
   - `bpc_top_eq_bp_top_iff_angelicPartialCorrectness`:
     `test b * p * test c * ⊤ = test b * p * ⊤ ↔ AngelicPartialCorrectness b p.toRel c`
     (`b ⊆ awlp p.toRel c`).
   - Compiling counterexamples on `Bool` (`p = {(false, true)}`) refute the literal reversed
     assignments:
     - `exists_top_bpc_eq_top_pc_not_angelicPartialCorrectness` (`b = c = {false}`):
       `⊤ * test b * p * test c = ⊤ * p * test c` holds while `AngelicPartialCorrectness` fails.
     - `exists_bpc_top_eq_bp_top_not_incorrectness` (`b = c = {true}`):
       `test b * p * test c * ⊤ = test b * p * ⊤` holds while both `Incorrectness` and
       `AngelicPartialIncorrectness` fail.

2. **Demonic vs. angelic prose gloss for partial incorrectness (`main.tex:328`)**:
   In Exegesis IV, partial incorrectness is formally defined via the Galois connection (`‡`) as
   `c ⊆ dslp p b` (equivalently `awp p c ⊆ b`, and in TopKAT `b * p * c * ⊤ = p * c * ⊤`,
   `main.tex:428`), which means that every state in `c` is either unreachable or *only* reachable
   from `b` (all predecessors lie in `b`). The informal prose paraphrase at `main.tex:328`—*"all
   states in `c` are either unreachable (from anywhere) or reachable from `b` by executing `p`"*—
   describes the strictly weaker *angelic* variant `AngelicPartialIncorrectness b p c`
   (`c ⊆ aslp p b`, characterized in TopKAT by `⊤ * test b * p * test c = ⊤ * p * test c`).
   - `partialIncorrectness_implies_angelicPartialIncorrectness` proves the forward implication.
   - `partialIncorrectness_iff_angelicPartialIncorrectness_of_isReversible` proves that the two
     notions coincide whenever `p` is reversible (left-unique / backwards-deterministic).
   - `exists_deterministic_partialIncorrectness_ne_angelicPartialIncorrectness` exhibits a
     deterministic total program on `Bool` (`fun _ ↦ false`, with `b = c = {false}`) where
     `AngelicPartialIncorrectness` holds while `PartialIncorrectness` (`c ⊆ dslp p b`) fails.
