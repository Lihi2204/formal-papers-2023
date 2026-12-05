module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liye Guo, Deivid Vale, "Analyzing Innermost
   Runtime Complexity Through Tuple Interpretations", arXiv:2303.13256,
   https://arxiv.org/abs/2303.13256, DOI: https://doi.org/10.4204/EPTCS.376.5. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_13256.BenchmarkExamples
public import Papers.arxiv_2303_13256.Defs
public import Papers.arxiv_2303_13256.ParametricShapes
public import Papers.arxiv_2303_13256.RuntimeComplexity
public import Papers.arxiv_2303_13256.RuntimeCounterexample
public import Papers.arxiv_2303_13256.Toyama
public import Papers.arxiv_2303_13256.TupleAlgebra

/-!
# Analyzing Innermost Runtime Complexity Through Tuple Interpretations (`arXiv:2303.13256`)

Lean 4 formalization of Liye Guo and Deivid Vale, *"Analyzing Innermost Runtime Complexity
Through Tuple Interpretations"* (`arXiv:2303.13256`, *Electronic Proceedings in Theoretical
Computer Science* 376, pp. 34–48, 2023, doi:10.4204/EPTCS.376.5), verified under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Module overview

* `Papers.«arxiv-2303.13256».Defs`: Section 2 preliminaries (curried first-order simple types,
  syntax signatures, pre-terms and typing judgment, typed terms, finite-domain substitutions,
  full and innermost rewriting, constructors vs. defined symbols, data and basic terms,
  derivation height, and `dc`/`idc`/`rc`/`irc` complexity measures) together with Section 3.1
  cost-size products (`def:cs-tuples`, `def:natural-prod-order`, `lemma:natural-prod-is-wf`).
* `Papers.«arxiv-2303.13256».TupleAlgebra`: Section 3 type interpretations (`def:cost-size-sets`,
  `lemma:cs-sets-cs-tuple`), semantic application (`def:semantic-app`, `lemma:semApp-type-sound`,
  `lemma:sem-app-is-sm`), tuple algebras and valuations (`def:cs-tuple-alg`, `def:term-int`,
  `lemma:cs-int-is-sound`), the substitution lemma (`def:subst-lift`, `lemma:sbst:lemma`), and
  innermost compatibility (`def:comp-trs-tuple-alg`, `thm:innermost-compatibility`, both under
  zero-cost normal forms and for general constructor TRSs with zero-cost constructors).
* `Papers.«arxiv-2303.13256».Toyama`: Toyama's TRS (`ex:toyama-trs-is-it`) and the Theorem 1
  compatibility counterexample without zero-cost normal forms.
* `Papers.«arxiv-2303.13256».RuntimeComplexity`: Section 4 `ℕ`-tuple interpretations, additive
  and linearly bounded constructor size bounds (`def:size-int-add-lin-bounded`,
  `lemma:add-linear-size-bounds`, `def:additive-int`), cost-bounded tuple interpretations
  (`def:cost-tuple-bounds`), and logarithmic, linear, and polynomial innermost runtime
  complexity bounds (`lemma:int-bounds-imply-irc-bounds`).
* `Papers.«arxiv-2303.13256».RuntimeCounterexample`: exponential-time counterexample to Lemma 8
  when constructors have nonzero cost (`not_irc_poly_without_zero_cost_constructors`).
* `Papers.«arxiv-2303.13256».BenchmarkExamples`: Examples 1, 2, and 4 (`nat`/`list` arithmetic
  and list TRS with linear and polynomial `irc` bounds) and intended-domain non-vacuity
  witnesses.
* `Papers.«arxiv-2303.13256».ParametricShapes`: Example 5 (`dbl` parametric constraint
  generation) and Section 5 parametric interpretation shapes (`def:int-shapes`).
-/

public section

namespace Papers.arxiv_2303_13256

end Papers.arxiv_2303_13256
