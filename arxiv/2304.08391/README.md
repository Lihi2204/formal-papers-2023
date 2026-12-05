# Formalization of *Reimplementing Mizar in Rust* (`arXiv:2304.08391`)

A Lean 4 (`v4.36.0`) formalization of the core syntax, semantics, attribute-closure reasoning,
requirement soundness metatheorem, analyzer natural-deduction skeleton, and all five soundness-bug
exhibits from Mario Carneiro, *Reimplementing Mizar in Rust* (`arXiv:2304.08391`). All theorems
are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
with zero `sorry`s and zero custom axioms.

## Source & Attribution

- **Title**: *Reimplementing Mizar in Rust*
- **Author(s)**: Mario Carneiro
- **Copyright**: \Copyright{Mario Carneiro}
- **Source**: https://arxiv.org/abs/2304.08391 (`arXiv:2304.08391`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Carriers Reused

- `Mathlib.Order.Closure` (`ClosureOperator`): models Mizar attribute inference ("rounding-up")
  and the lower/upper cluster equality criterion (`Attributes.lean`).
- `Mathlib.SetTheory.ZFC.Basic` (`ZFSet`, `ZFSet.powerset`): models Mizar's set-theoretic
  universe, `BOOLE`/`SUBSET` requirements (`Element of A`, `meets`), a concrete non-degenerate
  model of core Mizar syntax (`zfCoreModel`), and Exhibit 5 (`Syntax.lean`, `Requirements.lean`,
  `FlexAndAttrBugs.lean`).
- `Mathlib.Algebra.MvPolynomial.Eval` (`MvPolynomial`) and `Mathlib.Algebra.MonoidAlgebra.Basic`
  (`AddMonoidAlgebra`, `Finsupp`): model unbounded polynomial and Laurent-monomial evaluation in
  Exhibit 1 alongside Lean's 32-bit signed `Int32` arithmetic (`PolyAndSchematizerBugs.lean`).
- `Cslib.Foundations.Logic.InferenceSystem.Defs` (`Cslib.Logic.InferenceSystem`, `DerivableIn`):
  packages both the Section 3.3.1 arithmetic proof system (`FlexND`) and the Section 4 analyzer
  natural-deduction skeleton (`AnalyzerTag`) (`Requirements.lean`, `Analyzer.lean`).

## Module Structure

| Module | Paper sections | Contents |
| :--- | :--- | :--- |
| `Papers/arxiv_2304_08391/Syntax.lean` | §2, §3.1 | Core BNF grammar, negation desugaring, normalization invariants, de Bruijn levels vs. indices, typing reification, choice, and `zfCoreModel` witness |
| `Papers/arxiv_2304_08391/Attributes.lean` | §3.2, §4 | Conditional cluster registrations, `roundUpClosure : ClosureOperator (Set α)`, cluster equality, supercluster inconsistency, and `ℤ` witness |
| `Papers/arxiv_2304_08391/Requirements.lean` | §3.3, §3.3.1 | `BOOLE`/`SUBSET` requirement rules on `ZFSet`, **Theorem (sketch)** (`FlexND`), flex-conjunction equivalence, and compatibility-axiom sharpness |
| `Papers/arxiv_2304_08391/Analyzer.lean` | §4 | Outermost de Bruijn level substitution, fresh local constant invariance, all eight analyzer skeleton rules, and end-to-end soundness |
| `Papers/arxiv_2304_08391/PolyAndSchematizerBugs.lean` | §5.1, §5.2 | Exhibit 1 (`Int32` exponent overflow exploit + unbounded `MvPolynomial`/`AddMonoidAlgebra` soundness) and Exhibit 2 (schematizer polarity bug + sound repair) |
| `Papers/arxiv_2304_08391/FlexAndAttrBugs.lean` | §5.3, §5.4, §5.5 | Exhibit 3 (flex-and flattening/unfolding bug + sound repair), Exhibit 4 (endpoint-only equality bug + index-shift equivalence), and Exhibit 5 (`Element of bool B` + requirement-index-0 cancellation) |
| `Papers/arxiv_2304_08391.lean` | Umbrella | Re-exports all six leaf modules |

## Source-to-Lean Correspondence

All declarations live in `namespace Papers.arxiv_2304_08391`.

| Source item (`main.tex`) | Lean declaration(s) |
| :--- | :--- |
| Negation desugaring & `P ∨ Q` vs. `¬P → Q` (`§2`, L271) | `mkNeg`, `mkConj`, `mkImp`, `mkOr`, `mkIff`, `mkExists`, `mkOr_eq_mkImp_mkNeg`, `mkImp_eq_mkOr_mkNeg`, `evalFormula_mkImp`, `evalFormula_mkOr`, `evalFormula_mkIff`, `evalFormula_mkExists` |
| Core grammar & internal invariants (`§3.1`, L277–316) | `Term`, `MizarType`, `Attr`, `Formula`, `IsNormalized`, `normalize`, `isNormalized_normalize`, `evalFormula_normalize`, `mkNeg_involutive` |
| Indefinite description `the τ` (`§3.1`, L311) | `chooseOfType`, `evalTerm_choice_spec`, `zfCoreModel_nonvacuity` |
| Typing-attribute reification `(t : χ τ) ↔ (t is χ) ∧ (t : τ)` (`§3.1`, L318) | `evalFormula_qual_cons_attr` |
| De Bruijn levels vs. indices (`§3.1`, L325) | `levelToIndex`, `levelIndexEquiv`, `getElem_reverse_levelToIndex` |
| Attribute rounding-up & cluster equality (`§3.2`, L341) | `roundUpClosure`, `RoundedCluster`, `closure_eq_iff_subset_closure`, `RoundedCluster.upper_eq_iff`, `roundUp_sound` |
| Equalizer supercluster inconsistency (`§3.2`, L345) | `supercluster_inconsistent_sound`, `intClusterRules_sound`, `intCluster_nonvacuity` |
| `BOOLE` & `SUBSET` requirements (`§3.3`, L369–370) | `isElementOf`, `setsMeet`, `isElementOf_nonempty`, `isElementOf_of_mem`, `mem_of_isElementOf_nonempty`, `boole_union_empty`, `not_setsMeet_empty` |
| **Theorem (sketch)** (`§3.3.1`, L385–395) & flex-conjunction equivalence (L319, L383) | `FlexDerivation`, `FlexND`, `flexRangeDerivation`, `theorem_3_3_1_flexRange_derivable`, `flexDerivation_sound`, `nat_interval_iff_disjRange`, `flexConj_iff_forall_le`, `flexConj_one_three_iff` |
| Necessity of `NUMERALS + REAL` compatibility (`§3.3.1`, L397–401) | `swap12LE`, `compatibility_axiom_necessary` |
| Analyzer skeleton steps & soundness (`§4`, L426–443) | `instBound0Formula`, `evalFormula_instBound0`, `evalFormula_setConst_of_fresh`, `AnalyzerDerivation`, `AnalyzerTag`, `analyzerDerivation_sound`, `or_by_assume_not_derivable`, `analyzer_nonvacuity_zf` |
| Exhibit 1: polynomial arithmetic overflow (`§5.1`, L451–483) | `isOrdered`, `repeatedSquare`, `repeatedSquare_eq_pow`, `exhibit1_ordered_chain`, `MonomialExpr.expInt32`, `exhibit1_int32_overflow_milestones`, `exhibit1_buggyPolyEqualizer_unsound`, `exhibit1_mvPoly_sound`, `exhibit1_laurent_sound`, `exhibit1_unbounded_separates` |
| Exhibit 2: negation in the schematizer (`§5.2`, L484–501) | `SchemeFormula`, `buggyMatch`, `soundMatch`, `schemeFoo_valid`, `buggyMatch_accepts_exhibit2`, `exhibit2_buggySchematizer_unsound`, `exhibit2_soundSchematizer_sound`, `exhibit2_soundSchematizer_rejects` |
| Exhibit 3: flex-and unfolding (`§5.3`, L502–516) | `flexForallExpansion`, `exhibit3_flattening_four_conjuncts`, `exhibit3_expansion_true`, `buggyUnfoldFlexAnd`, `exhibit3_buggyUnfold_eq_and_false`, `exhibit3_buggyUnfold_unsound`, `soundUnfoldFlexAnd`, `exhibit3_soundUnfold_sound` |
| Exhibit 4: flex-and substitution (`§5.4`, L517–549) | `FlexAndRecord`, `FlexAndRecord.endpointEq`, `exhibit4F1`, `exhibit4F2`, `exhibit4_endpointEq`, `exhibit4_partA`, `exhibit4_truth_divergence`, `exhibit4_endpointEq_unsound`, `exhibit4_flexConj_shift_iff` |
| Exhibit 5: attributes that don't exist (`§5.5`, L550–575) | `exhibit5_step2`, `exhibit5_step3`, `exhibit5_mem_of_element_powerset`, `ReqEnv`, `exhibit5_double_bug_cancellation`, `exhibit5_guarded_requires_boole` |

## Formalization Notes

- **Private predicate body sort (`main.tex:302`, `arXiv:2304.08391`)**: The grammar display on
  line 302 writes `S(\vec{t}_i) := t'` for private predicates, whereas the explanatory prose on
  line 331 clarifies that private predicates carry a formula expansion; accordingly,
  `Formula.privPred` stores a `Formula` body.
- **Base case of Section 3.3.1 Theorem (sketch) (`main.tex:385-395`, `arXiv:2304.08391`)**: The
  inductive proof sketch states the inductive step using the `NUMERALS + REAL` compatibility
  lemma `a ≤ i → i = a ∨ succ(a) ≤ i`. The `n = 0` base case (`a ≤ i ∧ i ≤ a → i = a`) uses
  antisymmetry of `≤` from `REAL`, which is included explicitly as `FlexDerivation.leAntisymm` in
  `Requirements.lean`. Furthermore, `compatibility_axiom_necessary` constructs an explicit
  non-standard linear order `swap12LE` on `ℕ` verifying that antisymmetry and the linear-order
  axioms alone do not imply the flex-range implication without the cross-requirement compatibility
  lemma.
- **Empirical measurements (`§6`, `main.tex:576-619`)**: Section 6 reports Rust/Pascal source line
  counts and wall-clock/CPU timings for checking the Mizar Mathematical Library; these empirical
  software measurements are not mathematical claims and are outside the scope of the Lean 4
  formalization.
