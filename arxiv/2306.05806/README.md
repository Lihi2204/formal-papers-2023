# Robust Probabilistic Temporal Logics (`arXiv:2306.05806`)

Complete, `sorry`-free Lean 4 (`v4.36.0`) formalization of Martin Zimmermann, *"Robust Probabilistic Temporal Logics"* (`arXiv:2306.05806`), establishing all definitions, examples, expressiveness theorems, polynomial-time translations, and exact complexity classifications (`P` for `rPCTL` model checking; `PSPACE`-completeness for `PCTL*(◇,□)` and `rPCTL*` model checking) unconditionally under standard Lean axioms.

## Source & Attribution

- **Title**: *Robust Probabilistic Temporal Logics*
- **Author(s)**: Martin Zimmermann
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2306.05806 (`arXiv:2306.05806`)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalized Results

| Paper Item | Source Location (`arXiv:2306.05806`) | Lean Declaration (`Papers.arxiv_2306_05806.*`) |
| --- | --- | --- |
| DTMCs, cylinder measure, BSCC theorem, reachability linear system | Section 2.1 (`main.tex:293-317`) | `DTMC`, `DTMC.pathMeasure`, `DTMC.pathMeasure_cylinder`, `DTMC.ae_eventually_bscc_buchi`, `DTMC.reachProb_unique`, `DTMC.prob_coBuchiEvent_eq_reach`, `DTMC.prob_buchiEvent_eq_reach`, `RatDTMC` |
| Truth lattice `𝔹₄`, `PCTL(◇,□)` & `rPCTL` syntax/semantics | Section 3 (`main.tex:319-380`) | `TruthVal`, `CompOp`, `PCTLFormula`, `RPCTLFormula`, `PCTLFormula.Sat`, `PCTLFormula.rEval` |
| **Example 1** (`example:rpctl`) | Section 3 (`main.tex:382-396`) | `example1_robust_assume_guarantee` |
| **Lemma 1** (`lemma:pctl2rpctl`) | Section 3.1 (`main.tex:412-415`) | `lemma_pctl2rpctl_state`, `lemma_pctl2rpctl` |
| **Corollary 1** (`rPCTL` ≥ `PCTL(◇,□)`) | Section 3.1 (`main.tex:421-423`) | `corollary_rpctl_expressive_pctl` |
| **Theorem 1** (`theorem:rpctlmodelchecking`: `rPCTL` MC ∈ `P`) | Section 3.2 (`main.tex:443-446`) | `decideRPCTLMC`, `decideRPCTLMC_computableInPolyTime`, `rpctlModelChecking_mem_P` |
| `PCTL*(◇,□)` & `rPCTL*` syntax/semantics, generalization of `rPCTL` | Section 4 (`main.tex:492-571`) | `PCTLStarState`, `PCTLStarPath`, `RPCTLStarState`, `RPCTLStarPath`, `PCTLStarState.Sat`, `PCTLStarState.rEval`, `PCTLFormula.toStar_rEval`, `PCTLFormula.toStar_sat` |
| **Example 2** | Section 4 (`main.tex:573-581`) | `example2_path_assume_guarantee` |
| **Theorem 2** (`thm:rpctlstarexpressiveness`: `rPCTL*` ≡ `PCTL*(◇,□)` in poly time) | Section 4.1 (`main.tex:587-590`) | `theorem2_semantic_expressiveness`, `pctlStarElimImpDAG_computableInPolyTime`, `rpctlStarToPCTLStarDAG_computableInPolyTime`, `theorem2_rpctlStar_expressiveness_polyTime` |
| **Theorem 3** (`rPCTL*` & `PCTL*(◇,□)` MC are `PSPACE`-complete) | Section 4.2 (`main.tex:632-634`) | `pctlStarModelChecking_mem_PSPACE`, `polyTimeReducible_rPCTLStar_to_pctlStar`, `rpctlStarModelChecking_mem_PSPACE`, `pctlStarModelChecking_pspaceHard`, `rpctlStarModelChecking_pspaceHard`, `pctlStarModelChecking_pspaceComplete`, `rpctlStarModelChecking_pspaceComplete` |
| Non-degenerate 3-state fractional witnesses (`0111 ∈ 𝔹₄`) | Sections 3–4 | `witnessDTMC`, `witnessDTMC_valid`, `witnessRPCTLFormula_rEval`, `witness_rPCTLModelChecking_pos`, `witness_rPCTLModelChecking_neg`, `witness_rPCTLStarModelChecking_pos`, `witness_rPCTLStarModelChecking_neg`, `witness_pctlStarModelChecking_pos_and_neg` |

## Formalization Notes

During formalization of `main.tex` (`arXiv:2306.05806`), six minor mathematical discrepancies were identified in intermediate definitions, translation clauses, and example prose. Each is witnessed by a public compiling counterexample theorem in `Papers/arxiv_2306_05806/Expressiveness.lean` under standard Lean axioms, and the corresponding repaired formulation is proved throughout the main theorems:

1. **Bitwise `rPCTL` semantics under non-upward comparators `<, ≤, =` (`main.tex:361-376`)**:
   Evaluating the four bits of `P_{∼λ}(□̇ φ)` independently as `[μ(Safe) ∼ λ, μ(CoBüchi) ∼ λ, μ(Büchi) ∼ λ, μ(Reach) ∼ λ]` relies on upward monotonicity (`Safe ⊆ CoBüchi ⊆ Büchi ⊆ Reach`). For `<`, `≤`, and `=`, the resulting 4-bit vector can leave `𝔹₄` (e.g., yielding `1000 ∉ 𝔹₄`), and Lemma 1 fails under raw bit vectors. Witnessed by `Papers.arxiv_2306_05806.counterexample_rpctl_literalBits_leaves_B4`. We adopt the lattice-supremum semantics `TruthVal.ofBits` (choosing the largest `b ∈ 𝔹₄` whose condition holds, defaulting to `0000`), which agrees identically with Section 3 on `{≥, >}` and matches Section 4's `rPCTL*` semantics on all five comparators (`PCTLFormula.toStar_rEval`).

2. **Empty maximum set in `rPCTL*` probabilistic operator (`main.tex:537`)**:
   In `V_M(s, P_{∼λ} Φ) = max {b ∈ 𝔹₄ | μ_s({π | V_M(π, Φ) ≥ b}) ∼ λ}`, the set can be empty for `(>, 1)` or any downward/equality comparator `(<, λ)`, `(≤, λ)`, `(=, λ)`. Witnessed by `Papers.arxiv_2306_05806.counterexample_rpctlStar_max_set_empty`. Defining the supremum over `𝔹₄` with bottom element `0000` (`TruthVal.supPred`, where `sup ∅ = 0000`) makes the operator total and preserves all expressiveness and complexity theorems.

3. **Backward translation of negation (`main.tex:607`)**:
   The proof of Theorem 2 states `(¬φ)_t = ¬φ_t` for `t ≻ 0000`. However, because robust negation maps `1111 ↦ 0000` and every `t' ≺ 1111` to `1111`, we have `V(¬φ) ≥ t` iff `V(φ) < 1111` (for every `t ≻ 0000`), so the exact clause is `(¬φ)_t = ¬φ_{1111}`. Witnessed by `Papers.arxiv_2306_05806.counterexample_literal_neg_translation`.

4. **Backward translation of `P_{∼λ} Φ` for `<, ≤, =` (`main.tex:615`)**:
   The proof of Theorem 2 states `(P_{∼λ} Φ)_t = P_{∼λ} Φ_t`, which holds for upward comparators `{≥, >}` (where the set `{b | μ({π | V(π, Φ) ≥ b}) ∼ λ}` is downward closed) but fails for `<`, `≤`, `=` because `t ≤ sup S` requires `∃ b ≥ t, b ∈ S` rather than `t ∈ S`. Witnessed by `Papers.arxiv_2306_05806.counterexample_literal_prob_translation`. The repaired clause uses `⋁_{b ≥ t} P_{∼λ}(Φ_b)`, preserving linear DAG size and polynomial-time computability across all five comparators.

5. **Prose inversions in Examples 1 and 2 (`main.tex:394`, `main.tex:579`)**:
   Under robust implication (`a → b = 1111` if `a ≤ b`, else `b`), an implication evaluates to `t ≺ 1111` iff the consequent evaluates to `t` and the antecedent evaluates to a truth value strictly *larger* than `t`. Line 394 writes "strictly smaller" for the assumption in Example 1, and line 579 swaps the roles of `□̇ a` and `□̇ g` in Example 2. Witnessed by `Papers.arxiv_2306_05806.counterexample_examples_prose_inversions`; the repaired statements are proved in `example1_robust_assume_guarantee` and `example2_path_assume_guarantee`.

6. **Subformula-shared formula DAGs for polynomial-time Theorem 2 (`main.tex:329, 589, 610-611`)**:
   Unfolding `(φ₁ → φ₂)_t` into an unshared syntax tree duplicates subformulas at each truth value `t ∈ 𝔹₄`, incurring `≥ 4^n` tree blowup on the linear-size implication chain `impChain n` (size `2n + 1`). Witnessed by `Papers.arxiv_2306_05806.counterexample_impChain_treeSize_exponential`. Representing formulas as subformula-shared DAGs (`PCTLStarDAG`, matching the paper's closure-size definition `|φ| = |cl(φ)| + max |λ|` at `main.tex:329`) yields linear-size (`2|V|` forward, `4 + 10|V|` backward) polynomial-time translations in `StarDAGTranslations.lean` and `PolyTimeTranslation.lean`.

## Module Overview

- `Papers/arxiv_2306_05806.lean` — Root re-export of all 22 submodules.
- `Papers/arxiv_2306_05806/DTMC.lean` — Finite DTMCs, canonical Markov chain law (`TauCeti.Probability.markovChainLaw`), cylinder measures, BSCC theorem, reachability linear system, and `RatDTMC`.
- `Papers/arxiv_2306_05806/Logics.lean` — `𝔹₄`, `CompOp`, `PCTL(◇,□)`, `rPCTL`, `PCTL*(◇,□)`, `rPCTL*`, and embedding `PCTLFormula.toStar`.
- `Papers/arxiv_2306_05806/Expressiveness.lean` — Lemma 1, Corollary 1, Examples 1–2, semantic Theorem 2, and all six public counterexamples.
- `Papers/arxiv_2306_05806/RPCTLAlgorithm.lean` & `RPCTLModelChecking.lean` — Exact rational Gaussian-elimination algorithm and `P` membership proof (**Theorem 1**).
- `Papers/arxiv_2306_05806/StarDAGTranslations.lean` & `PolyTimeTranslation.lean` — Linear-size DAG encodings, semantic correctness, and `ComputableInPolyTime` certificates (**Theorem 2**).
- `Papers/arxiv_2306_05806/NewtonCsanky.lean`, `PSpaceMatPow.lean`, `PSpaceCRTSign.lean` — Newton identities, Csanky modular determinant, and Chinese Remainder exact sign in `PSPACE`.
- `Papers/arxiv_2306_05806/VardiWolperAutomaton.lean`, `BSCCMeasureTools.lean`, `VardiWolperSCC.lean`, `VardiWolperSystem.lean` — Vardi–Wolper Büchi product automaton, accepting BSCC measure equivalence, and invertible integer Cramer linear system.
- `Papers/arxiv_2306_05806/RPCTLStarPSpaceOracle.lean`, `RPCTLStarPSpaceCerts.lean`, `RPCTLStarPSpace.lean` — Polynomial-space reachability/SCC oracles and `PSPACE` membership for `PCTL*(◇,□)` and `rPCTL*` (**Theorem 3**, upper bound).
- `Papers/arxiv_2306_05806/RPCTLStarHardnessDefs.lean`, `RPCTLStarHardnessSem.lean`, `RPCTLStarHardnessPoly.lean`, `RPCTLStarHardness.lean` — Polynomial-time reduction from `Cslib.Complexity.NCL.HWord` to `PCTL*(◇,□)` and `rPCTL*` model checking (**Theorem 3**, `PSPACE`-hardness & `PSPACE`-completeness).
- `Papers/arxiv_2306_05806/Witnesses.lean` — Concrete 3-state fractional joint witnesses across all three model-checking languages.

## Upstream Libraries Used

- **`Mathlib`**: Measure theory, matrices and determinants, `ZMod` and `Nat.Primes`, `FinEnum`, `Relation.ReflTransGen`, `Finset`, and tactics.
- **`TauCeti`**: `TauCeti.Probability.markovChainLaw`, `Matrix.rowStochastic`, `Matrix.rowStochastic.toKernel`, `TauCeti.Probability.shift`, and Markov chain shift-invariance theorems.
- **`Cslib` & `CslibFrontier`**: Multi-tape Turing machine complexity classes (`Cslib.Complexity.P`, `PSPACE`, `PSPACEHard`, `PSPACEComplete`, `PolyTimeReducible`), `ComputableInPolyTime`, `ComputableInPolySpace`, Savitch / graph reachability in `PSPACE`, `Cslib.LinearAlgebra.RationalElimination`, `Cslib.PrefixParser`, `enc_structure`, binary/unary/rational/list encodings, and `Cslib.Complexity.NCL.HWord.exists_language_pspaceHard`.
