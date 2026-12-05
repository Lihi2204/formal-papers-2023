# Auto-Regressive Next-Token Predictors are Universal Learners (`arXiv:2309.06979`)

Lean 4 formalization of the theoretical results in Eran Malach, *"Auto-Regressive Next-Token
Predictors are Universal Learners"* (`arXiv:2309.06979`), proved unconditionally under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Auto-Regressive Next-Token Predictors are Universal Learners*
- **Author(s)**: Eran Malach
- **Copyright**: Copyright © 2023 Eran Malach (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2309.06979 (`arXiv:2309.06979`); arXiv:2309.06979
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Modules

Sections 1–3 and Appendix A of `main.tex` contain the theoretical
framework and proofs (Sections 4–5 and Appendices B–C report empirical experiments on TinyStories
and integer multiplication). All 12 formal mathematical definitions, theorems, and corollaries are
formalized in `namespace Papers.arxiv_2309_06979`:

- `Papers/arxiv_2309_06979.lean` — Top-level entry module re-exporting all submodules.
- `Papers/arxiv_2309_06979/Defs.lean` — Auto-regressive functions, rollout/trace semantics,
  teacher-forcing error, AR learnability, linear next-token predictors (`H^Lin_t`, `H^Lin`),
  target computation and approximation, length complexity, and parity classes (`P_n`, `P_{m,k}`,
  `H^(k)`).
- `Papers/arxiv_2309_06979/Learnability.lean` — Theorem 3.3 (`thm:ar_learnability`, exact
  sample/error reduction + uniform polynomial-time TM reduction), Natarajan/VC PAC and AR
  learnability of `H^Lin`, and Theorem 3.6 (`thm:app_learning`).
- `Papers/arxiv_2309_06979/Circuits.lean` — Theorem 3.8 (`thm:boolean_circuit`), De Morgan to
  weighted-threshold circuit translation, and Corollary 3.9 (both ERM/VC linear AR and constructive
  Perceptron online-to-batch universal learning of Turing-computable functions).
- `Papers/arxiv_2309_06979/LengthComplexity.lean` — Linear threshold circuit length complexity,
  Kautz (1961) `(Nat.log 2 n + 1)`-gate parity threshold circuit, Theorem 3.11 (`thm:parity_lc`),
  Theorem 3.12 (`thm:parity_lc2`, exact length complexity, `Θ(n / k)` integer and real bounds,
  uniform `ε`-approximation lower bound, and `k = 1` impossibility).
- `Papers/arxiv_2309_06979/Witnesses.lean` — Non-degenerate intended-domain joint witnesses for all
  main theorems and explicit boundary counterexamples.

## Upstream Carriers Reused

The formalization directly builds on canonical upstream `Mathlib`, `Cslib`, and `CslibFrontier`
definitions and theorems:

- **PAC learning & VC / Natarajan bounds**: `Cslib.MachineLearning.PACLearning.{ConceptClass,
  LabeledSample, Learner, error, optimalError, IsPACLearnerFor}`,
  `CslibFrontier.MachineLearning.PACLearning.{IsRealizableBy, realizableDistributions,
  exists_isERM, positivityClass, card_le_finrank_of_setShatters_positivityClass, vcSampleSize,
  natarajanSampleSize, IsConsistent.measure_pi_lt_error_le_of_vcSampleSize_le,
  IsConsistent.measure_pi_lt_error_le_of_natarajanSampleSize_le}`.
- **Online learning & Perceptron**: `Cslib.MachineLearning.OnlineLearning.MistakeBound.{
  OnlineLearner, signedLabel, perceptron, mistakes_perceptron_mul_sq_le, prefixMajority,
  lintegral_error_prefixMajority_le, isMeasurableLearner_of_countable}`.
- **Boolean & linear threshold circuits, Turing machines, and `P ⊆ P/poly`**:
  `Cslib.Circuits.{Circuit, Program, Line, Wire}`,
  `Cslib.Circuits.Boolean.{signature, interpretation}`,
  `Cslib.Circuits.Boolean.WeightedThreshold.{Op, signature, interpretation, inputWeight,
  gateWeight, eval_gate_eq, gateWeight_eq_zero_of_le, ofThreshold}`,
  `Cslib.Circuits.Boolean.Unbounded.deMorganToUnbounded`,
  `Cslib.Circuits.Boolean.Threshold.ofUnbounded`,
  `Cslib.Circuits.Boolean.exists_complexity_slice_le_of_computableInTime`,
  `Turing.MultiTapeTM.{ComputableInTimeAndSpaceOfLength, ComputableInPolyTime}`, and the
  `CslibFrontier.Tactic.PolyTime` certificate tactic.
- **Parities and uniform finite distributions**: `Cslib.{BitString, parityOn, parity,
  parityOn_eq_sum, parityOn_union, parityOn_symmDiff, card_filter_parityOn_eq}`,
  `Cslib.Probability.PMF.{uniformOfFintype, toMeasure_uniformOfFintype}`.

## Source-to-Lean Correspondence

| Paper Item (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2309_06979.*`) | Notes |
| :--- | :--- | :--- |
| Theorem 1.1 (informal, `main.tex:684-687`) | `corollary_turing_computable_linear_ar_learnable`, `corollary_turing_computable_perceptron_ar_learnable` | Informal preview of Corollary 3.9 |
| Definition (AR Learnability, `main.tex:756-760`) | `arError`, `IsARRealizableByFun`, `IsARRealizableBy`, `IsARLearnerFor`, `IsProperARLearnerFor`, `IsARLearnableWith`, `IsARLearnable` | Teacher-forcing sequence error over horizon `T` |
| Theorem 3.3 (`thm:ar_learnability`, `main.tex:766-769`) | `theorem_ar_learnability`, `theorem_ar_learnability_proper`, `isARLearnerFor_arProductClass`, `isProperARLearnerFor_arInfProductClass`, `theorem_ar_learnability_polytime` | Exact `m(ε/T, δ/T)` reduction + uniform polytime TM reduction |
| Definition (Linear Predictors `H^Lin_t`, `main.tex:778-780`) | `argmaxToken`, `linearScore`, `linearPredictor`, `LinearPredictorClass`, `LinearARClass`, `oneHotEmbedding` | General finite `D`, `ψ : D → ℝ^d`; `H^Lin` learnability proved via `isProperARLearnerFor_linearARClass` / `isARLearnable_linearARClass` |
| Definition (`def:target_approx`, `main.tex:792-795`) | `ARComputes`, `AREpsApproximates` | Exact computation and `ε`-approximation at step `T` |
| Theorem 3.6 (`thm:app_learning`, `main.tex:801-804`) | `theorem_app_learning`, `theorem_app_learning_proper`, `measure_arOutput_ne_le_arError` | Rollout disagreement bounded by teacher-forcing error |
| Definition (Linear Threshold Function, `main.tex:813-816`) | `Cslib.Circuits.Boolean.WeightedThreshold.{Op, signature, interpretation}` | Upstream `CslibFrontier` carrier |
| Theorem 3.8 (`thm:boolean_circuit`, `main.tex:820-823`) | `theorem_boolean_circuit`, `theorem_boolean_circuit_oneHot` | Any `LinearIndependent ℝ ψ` (incl. `oneHotEmbedding`), `1 ≤ n`, `1 ≤ T` |
| Corollary 3.9 (`main.tex:829-831`) | `turing_computable_by_linearAR`, `corollary_turing_computable_linear_ar_learnable`, `corollary_turing_computable_perceptron_ar_learnable` | Both ERM/VC linear AR and constructive Perceptron online-to-batch guarantees |
| Definition (Length Complexity, `main.tex:846-848`) | `ComputesInSteps`, `HasLengthComplexity`, `ApproxInSteps`, `HasApproxLengthComplexity` | Plus `computesInSteps_weightedThresholdCircuitClass` (`main.tex:850`) |
| Theorem 3.11 (`thm:parity_lc`, `main.tex:863-866`) | `kautzParityCircuit`, `kautzParityCircuit_computes`, `theorem_parity_lc`, `theorem_parity_lc_oneHot`, `theorem_parity_lc_log_bound` | Explicit `(Nat.log 2 n + 1)`-gate Kautz (1961) circuit; `T ≤ log₂ n + 1` |
| Theorem 3.12 (`thm:parity_lc2`, `main.tex:876-879`) | `boundedParityAR_eval_eq_parityOn`, `theorem_parity_lc2_exact`, `theorem_parity_lc2`, `theorem_parity_lc2_real`, `not_approxInSteps_boundedParityAR_uniform`, `theorem_parity_approx_lc2_exact` | Exact `T = max 1 ((n + k - 3) / (k - 1))`, `n / k ≤ T ≤ 2n / k` for `2 ≤ k ≤ n`, and uniform approximation lower bound for `ε < 1/2` |

## Formalization Notes

1. **Embedding non-degeneracy for bias-free linear predictors (`main.tex:778-780, 820-823`, `arXiv:2309.06979`)**:
   In Definition 3.4 (`main.tex:778-780`), linear next-token predictors are written without an
   explicit additive bias term as `h_W(x, z) = arg max_{a ∈ D} ⟨W_a, ψ([x, z])⟩`. For an injective
   embedding `ψ` with `ψ(false) = 0` (such as the 1-dimensional indicator embedding
   `degenerateIndicatorEmbedding : false ↦ ![0], true ↦ ![1]`), every linear score vanishes on the
   all-`false` context at step `t = 0`, so ties break uniformly and no `h ∈ H^Lin` can compute the
   1-gate constant-`false` linear threshold circuit in `T = 1` step
   (`Papers.arxiv_2309_06979.counterexample_degenerate_embedding_bias_free`). Taking `ψ` to have
   linearly independent token embeddings (`LinearIndependent ℝ ψ`, satisfied by the canonical
   one-hot embedding `oneHotEmbedding : false ↦ ![1, 0], true ↦ ![0, 1]`) and `n ≥ 1` allows
   extracting both indicator coordinates and a constant bias from `ψ(x_0)`, so
   `Papers.arxiv_2309_06979.theorem_boolean_circuit` holds unconditionally for all such `ψ`.

2. **Degree lower bound `k ≥ 2` and sharp lower-bound proof in Theorem 3.12 (`main.tex:873-879, 1083-1087`, `arXiv:2309.06979`)**:
   - The setup in `main.tex:873` introduces `H^(k)` for "every `k ≤ n`" without explicitly stating
     `k ≥ 2`, although the tree-depth argument in `main.tex:1084` writes `log_k(n)`. At `k = 1`,
     each step can copy at most one input bit or prior token, so for every `n ≥ 2` and every finite
     horizon `T`, `BoundedParityARClass n 1` cannot compute `ParityClass n`
     (`Papers.arxiv_2309_06979.not_computesInSteps_boundedParityAR_one`, concrete witness at
     `n = 2` in `Papers.arxiv_2309_06979.counterexample_parity_lc2_k_eq_one`).
   - In the lower-bound proof (`main.tex:1086`), the intermediate remark that the support size
     `|A_t|` increases by at most `k` at each step can fail when a single step XORs `k` previously
     computed large-support parities, yet the `Θ(n / k)` theorem itself holds sharply. We prove the
     exact support bound `|A_t| ≤ 1 + (k - 1) * (t + 1)` via the transitive step-dependency set
     `R(t)` (`Papers.arxiv_2309_06979.boundedParityAR_eval_eq_parityOn`), yielding the exact
     length complexity `max 1 ((n + k - 3) / (k - 1))` (`theorem_parity_lc2_exact`), the
     two-sided bound `n / k ≤ T ≤ 2n / k` for all `2 ≤ k ≤ n` (`theorem_parity_lc2`,
     `theorem_parity_lc2_real`), and the uniform `ε`-approximation lower bound for all `ε < 1/2`
     (`not_approxInSteps_boundedParityAR_uniform`, `theorem_parity_approx_lc2_exact`).
