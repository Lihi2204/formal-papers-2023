# Skipping Scheme for Gate-hiding Garbled Circuits (`arXiv:2312.02514`)

Lean 4 formalization of Ke Lin, *"Skipping Scheme for Gate-hiding Garbled Circuits"*
(`arXiv:2312.02514`), built on canonical garbling, circuit, probability, and polynomial-time
foundations from `Cslib`, `CslibFrontier`, and `Mathlib` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

All sound definitions, prime-implicant rules, skipping-gate correctness proofs, efficiency bounds,
and Hop-2 ciphertext statistical-distance bounds from `main.tex` are
proved unconditionally under standard Lean axioms. Two discrepancies in the source preprint are
formalized explicitly:

1. **Repairable CSS decryption omission (Section 3.1 / Section 4.1)**: the literal decryption line
   of `EvalCSS` (`fig:css`, `main.tex:489, 633`) omits unmasking the ciphertext by the chained
   context `c_λ^{k-1}` before decryption. We prove a concrete counterexample to the literal formula
   and prove full single-gate and inductive chain correctness for the repaired unmasking step.
2. **Irreparably false privacy claims (Section 4.2)**: Lemma `lem:symmetry_gc`, Hop 1 of Theorems
   `thm:untriggered_privacy`, `thm:triggered_privacy`, `thm:privacy_with_trigger_state` and Lemma
   `lem:gc_oracle_equiv`, Theorem `thm:security_oracle_tau`, and Corollary `cor:security_ss` are
   false as stated under their hypotheses. Each is disproved unconditionally under standard Lean
   axioms on canonical `Cslib.Crypto.Garbling` carriers (with non-vacuity witnesses including a
   correct patched `PointPermute` garbling scheme), and strictly dependent security conclusions are
   not formalized.

## Source & Attribution

- **Title**: *Skipping Scheme for Gate-hiding Garbled Circuits*
- **Author(s)**: Ke Lin
- **Copyright**: Copyright © 2023 Ke Lin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2312.02514v1 (`arXiv:2312.02514v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Refuted Key Results

Each refuted claim below is disproved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) under all standing and local hypotheses of the preprint:

- **Lemma `lem:symmetry_gc`** (`main.tex:880-887`, `arXiv:2312.02514`): refuted by
  `Papers.arxiv_2312_02514.not_symmetry_gc`, `Papers.arxiv_2312_02514.refute_symmetry_gc`
  (distinguishing advantage `1` for every valid circuit garbling scheme, contradicting
  negligibility), and `Papers.arxiv_2312_02514.refute_symmetry_gc_pointPermute` (certified
  polynomial-time adversary `Papers.arxiv_2312_02514.symDistinguisher` on the gate-hiding
  `PrvSimSecure` scheme `Cslib.Crypto.Garbling.PointPermute.scheme`). Giving the adversary full
  encoding information `e` alongside `(C̃, d)` allows evaluating `C̃` directly on `y`, recovering
  `C(y) = [true]` under `e` versus `C(x) = [false]` under any `e'` satisfying
  `En(e', y) = En(e, x)`. The true gate-hiding input-flip symmetry transforms the circuit via
  `Papers.arxiv_2312_02514.flipInputConventional` (leaving `Φ_topo` invariant).
- **Hop 1 of Theorem `thm:untriggered_privacy`** (`main.tex:673-745`, `arXiv:2312.02514`),
  **Theorem `thm:triggered_privacy`** (`main.tex:750-849`, `arXiv:2312.02514`),
  **Theorem `thm:privacy_with_trigger_state`** (`main.tex:855-865`, `arXiv:2312.02514`), and
  **Lemma `lem:gc_oracle_equiv`** (`main.tex:869-872`, `arXiv:2312.02514`): refuted by
  `Papers.arxiv_2312_02514.not_ut_simulator_hop1`,
  `Papers.arxiv_2312_02514.refute_ut_simulator_hop1` (simulator `S_UT` of
  `fig:ut_game_simulator` incurs advantage `14 / 15 > 2^{-(λ - 1)}` for all `λ ≥ 2` on
  `uniqueSkipLeftCircuit`, whose unique skippable pair is `{0, 1}` among `15` wire pairs),
  `Papers.arxiv_2312_02514.not_any_topo_simulator_pair_leak`, and
  `Papers.arxiv_2312_02514.refute_any_topo_simulator_pair_leak` (every simulator seeing only
  `(Φ_topo(C), C(x), τ_st)` incurs advantage at least `1 / 2` on `uniqueSkipLeftCircuit` vs.
  `uniqueSkipRightCircuit`, which share identical topology, output `[false]`, and untriggered
  state on `sharedUntriggeredInput` but have disjoint unique skippable wire pairs `{0, 1}` and
  `{2, 3}`). The skip-gate context `S^{SS}` exposes the selected skippable wire pairs `𝒫`, which
  depend on the hidden gate truth tables; by contrast, the Hop-2 ciphertext statistical-distance
  bounds (`n_c · 2^{-(λ - 1)}`, `(2 n_c - 1) · 2^{-λ}`, `(4 n_c - 1) · 2^{-λ}`) are sound and
  formally proved.
- **Theorem `thm:security_oracle_tau`** (`main.tex:900-907`, `arXiv:2312.02514`): refuted
  literally by `Papers.arxiv_2312_02514.not_security_oracle_tau_literal` /
  `Papers.arxiv_2312_02514.refute_security_oracle_tau_literal` (fixed `x = [false, false, false]`
  on `and3Circuit` yields distinguishing gap `1 / 2` between `𝒪_τ` and a uniform bit oracle `H`)
  and under uniform unknown inputs by `Papers.arxiv_2312_02514.not_security_oracle_tau_bayesian` /
  `Papers.arxiv_2312_02514.refute_security_oracle_tau_bayesian` (every randomized, even
  unbounded, predictor seeing only `s = C(x)` succeeds with probability `≤ 1 / 4`, whereas an
  explicit deterministic predictor seeing `(s, τ(x))` achieves `3 / 8`, a constant gap of
  `1 / 8`).
- **Corollary `cor:security_ss`** (`main.tex:912-915`, `arXiv:2312.02514`): refuted by
  `Papers.arxiv_2312_02514.refute_security_ss_not_prvSimSecure` (certified `TwoStage.IsPPT`
  adversary `skipPrvSimAdversary` breaking `Scheme.PrvSimSecure phiTopo` with advantage `1 / 2`
  against every simulator), `Papers.arxiv_2312_02514.refute_security_ss_prvInd_input`
  (`prvIndAdvantage = 1` on same-circuit, same-output queries `(and3Circuit, [true, true, false])`
  vs. `(and3Circuit, [false, false, false])`),
  `Papers.arxiv_2312_02514.refute_security_ss_prvInd_gateHiding` (`prvIndAdvantage = 1` on
  same-topology, same-input, same-output queries `(xor3Circuit, [false, false, false])` vs.
  `(and3Circuit, [false, false, false])`), and
  `Papers.arxiv_2312_02514.nonvacuity_patched_pointPermute_refutation` (concrete non-vacuity
  witness `patchedPointPermuteScheme family`, which is `IsCircuitScheme` and `Correct` yet fails
  `PrvSimSecure phiTopo`, whereas unpatched `PointPermute.scheme family` satisfies
  `PrvSimSecure phiTopo` for every `PseudorandomFunction family`).

Downstream results not formalized (depend on refuted `lem:symmetry_gc`, Hop 1 of
`thm:untriggered_privacy` / `thm:triggered_privacy` / `thm:privacy_with_trigger_state` /
`lem:gc_oracle_equiv`, `thm:security_oracle_tau`, and `cor:security_ss`): the full Hop-1 + Hop-2
simulation-privacy claims of Theorems `thm:untriggered_privacy`, `thm:triggered_privacy`, and
`thm:privacy_with_trigger_state`, Lemma `lem:gc_oracle_equiv`, Lemma `lem:symmetry_gc`, Theorem
`thm:security_oracle_tau`, and Corollary `cor:security_ss` as stated in Section 4.2.

## Formalization Notes

- **CSS decryption unmasking omission (`fig:css`, `main.tex:489, 633`, `arXiv:2312.02514`)**:
  In `GenCSS`, ciphertext `c_0^k` (and `c_1^k`) is computed as
  `Enc_{k_0^k}(R) ⊕ c_λ^{k-1}`, where `c_λ^{k-1}` is the `λ`-bit context mask derived from the
  previous skip gate (`main.tex:441-443, 471`). In `EvalCSS` (`main.tex:489`) and the Section 4.1
  correctness check (`main.tex:633`), the ciphertext is passed directly to `Dec` without first
  XORing back `c_λ^{k-1}`. Under `xorBitVecCipher` (or any cipher where `Dec_k(ct ⊕ m) ≠ Dec_k(ct)`
  for `m ≠ 0`), literal `evalCSSGateLiteral` returns `R ⊕ c_λ^{k-1} ≠ R`
  (`evalCSSGateLiteral_ne_plaintext`, concrete witness `evalCSSGateLiteral_counterexample`).
  Unmasking `ct ⊕ c_λ^{k-1}` prior to decryption (`evalCSSGateStep`) restores exact single-gate
  and inductive chain correctness (`evalCSSGateStep_triggered_v0`, `evalCSSGateStep_triggered_v1`,
  `evalCSSGateStep_untriggered_v3`, `evalCSSGateStep_untriggered_v4`, `evalCSSChain_correct`,
  `patchedEval_cssChain_correct`).
- **Context-mask subscript notation (`eqa:css_chain`, `main.tex:442`, `arXiv:2312.02514`)**:
  Equation `eqa:css_chain` writes `c_α^{k-1}` inside `G_c^k` whereas `main.tex:446, 471, 487`
  specify the `λ`-bit ciphertext mask `c_λ^{k-1}`; the formalization uses the `λ`-bit mask
  `c_λ^{k-1}` consistent with `fig:css`.
- **Corollary of Definition 1 domain (`main.tex:336-338`, `arXiv:2312.02514`)**:
  For an `n`-input Boolean function, `k`-implicativity requires `k < n` (matching Definition 1,
  `main.tex:330`), so `r`-implicativity implies `m`-implicativity for every `r ≤ m < C.n` (and in
  particular for all `r < m < C.n`, proved in `isKImplicative_mono` and
  `circuitIsKImplicative_of_lt`).
- **Appendix A.1 prime-implicant remark (`main.tex:969-976`, `arXiv:2312.02514`)**:
  Rules 1 (`unique_primeImplicant_skippable`) and 2a (`primeImplicant_card_one_skippable`) produce
  full same-output skippable wire pairs (`IsSameOutputSkippablePair`, two triggering assignments
  fixing the same output). Rule 2b (`|P| = 2`, `primeImplicant_card_two_forcesConstant`) certifies
  a single forcing assignment (`2`-implicativity) rather than a two-assignment skippable pair;
  `disjTwoPairCircuit_pair01_not_skippable` witnesses the remark at `main.tex:974-976` that two
  distinct size-2 prime implicants need not share a wire to yield a skippable pair.
- **Inter-subcircuit DAG depth (`thm:upper_bound_inter_costs`, `main.tex:1010-1017`,
  `arXiv:2312.02514`)**:
  In a general DAG with multiple paths of different lengths from a subcircuit `C_j` to `C_final`,
  each subcircuit's worst-case decay factor `ρ^{depth(C_j)}` is governed by the *minimum* number
  of directed edges from `C_j` to `C_final` (`SubcircuitDAG.revDepth`), because `0 ≤ ρ ≤ 1` makes
  `ρ^d` antitone in `d`. With this canonical depth, `SubcircuitDAG.eac_le_weighted_sum` holds for
  every acyclic subcircuit DAG.
- **Minor notation typos noted for reference**: `main.tex:284` writes `W_input` where `W_output`
  is meant for decoding information `d`; `main.tex:676, 753, 858` write "there exists a PPT
  adversary" where standard simulation privacy quantifies over all PPT adversaries (our Hop-2
  bounds hold for all randomized distinguishers, and our Hop-1 / `cor:security_ss` refutations
  exhibit explicit adversaries breaking every simulator).
- **Section 4.2 Hop-1 vs. Hop-2 separation and unconditional refutations (`main.tex:673-915`,
  `arXiv:2312.02514`)**:
  The Hop-2 indistinguishability steps (`dist_uniformCiphertexts_filter_eq`,
  `untriggered_hop2_advantage_le`, `triggered_hop2_advantage_le`, `combined_hop2_bound_eq`,
  `negligible_combined_hop2_bound`) are mathematically sound and proved in full generality. By
  contrast, the Hop-1, symmetry-lemma, trigger-oracle, and patched-scheme privacy claims in
  Section 4.2 are refuted unconditionally under standard Lean axioms by
  `Papers.arxiv_2312_02514.not_symmetry_gc` (and `refute_symmetry_gc`,
  `refute_symmetry_gc_pointPermute`), `Papers.arxiv_2312_02514.not_ut_simulator_hop1` and
  `Papers.arxiv_2312_02514.not_any_topo_simulator_pair_leak` (and `refute_ut_simulator_hop1`,
  `refute_any_topo_simulator_pair_leak`),
  `Papers.arxiv_2312_02514.not_security_oracle_tau_literal` and
  `Papers.arxiv_2312_02514.not_security_oracle_tau_bayesian` (and
  `refute_security_oracle_tau_literal`, `refute_security_oracle_tau_bayesian`), and
  `Papers.arxiv_2312_02514.refute_security_ss_not_prvSimSecure` (together with
  `refute_security_ss_prvInd_input`, `refute_security_ss_prvInd_gateHiding`, and the concrete
  correct witness `nonvacuity_patched_pointPermute_refutation`).

## Module Structure

| Module | Contents |
| --- | --- |
| `Papers.arxiv_2312_02514.Defs` | Upstream bridges, `k`-implicative / skippable / prime-implicant defs, PSS & CSS constructions, auxiliary-scheme security, validated witness circuits |
| `Papers.arxiv_2312_02514.Implicants` | Monotonicity, Corollary of Def 1, Appendix A.1 selection rules & Remark witness, skippable-pair classifications |
| `Papers.arxiv_2312_02514.SkippingCorrectness` | Output-label constancy, PSS & patched-GC correctness, literal CSS counterexample & repaired CSS chain correctness, `n`-implicative covering pairs |
| `Papers.arxiv_2312_02514.Efficiency` | Triggering probabilities (`prop:trigger_prob`), intra-subcircuit costs (`prop:intra_costs`, Table 1), DAG decay & upper bound (`thm:upper_bound_inter_costs`), chain corollary |
| `Papers.arxiv_2312_02514.SecurityAnalysis` | Sound Hop-2 statistical-distance bounds, true `Φ_topo`-preserving input-flip symmetry, and all Section 4.2 unconditional refutations |
| `Papers.arxiv_2312_02514.PatchedScheme` | Concrete patched `PointPermute` garbling scheme, `Scheme.Correct`, polynomial-time trigger test, and non-vacuity witness |
| `Papers.arxiv_2312_02514` | Root re-export module |

## Formalized Results

| Source Item (`main.tex`) | Status | Lean Declaration(s) in `Papers.arxiv_2312_02514` |
| --- | --- | --- |
| Preliminaries: Circuits & Garbling Scheme (`main.tex:276-303`) | Formalized (upstream reuse) | `BooleanCircuit`, `ValidBooleanCircuit`, `CircuitTopology`, `topoSideInfo`, `circSideInfo`, `GarblingScheme` |
| Definition 1 (`def:k-implicative`, `main.tex:329-335`) | Formalized | `IsKImplicative`, `CircuitIsKImplicative` |
| Corollary of Definition 1 (`main.tex:336-338`) | Formalized | `isKImplicative_mono`, `circuitIsKImplicative_of_lt` |
| Definition 2 (`def:skippable`, `main.tex:352-360`) | Formalized | `ForcesConstantWith`, `ForcesConstant`, `IsSkippablePair`, `IsSameOutputSkippablePair`, `CircuitIsSkippablePair`, `isSkippablePair_imp_two_implicative` |
| Garbled output-label constancy (`main.tex:374`) | Formalized | `garbleWith_evaluate_eq_of_eval_eq` |
| PSS construction & correctness (`fig:pss`, `main.tex:379-410, 607-618`) | Formalized | `PSSGate`, `PSSSaltValid`, `genPSSGate`, `evalPSSGate`, `evalPSS`, `evalPSSGate_triggered_v0`, `evalPSSGate_triggered_v1`, `evalPSSGate_untriggered`, `evalPSS_sound` |
| CSS construction & correctness (`fig:css`, `main.tex:418-492, 619-636`) | Counterexample + sharp repair | `evalCSSGateLiteral_ne_plaintext`, `evalCSSGateLiteral_counterexample`, `CSSPrimitives`, `CSSGate`, `genCSSGate`, `evalCSSGateStep`, `evalCSSChain`, `evalCSSGateStep_triggered_v0`, `evalCSSGateStep_triggered_v1`, `evalCSSGateStep_untriggered_v3`, `evalCSSGateStep_untriggered_v4`, `evalCSSChain_correct` |
| `n`-implicative pair extension (`main.tex:496-503`) | Formalized | `coveringPairs`, `coveringPairs_match_iff` |
| Patched Garbling Scheme (`fig:patched_garbling_scheme`, `main.tex:510-533`) | Formalized | `patchedEval`, `patchedEval_pss_garbleWith_correct`, `patchedEval_cssChain_correct`, `patchedPointPermuteScheme`, `patchedPointPermuteScheme_correct` |
| Proposition 1 (`prop:trigger_prob`, `main.tex:553-556`) | Formalized | `serialSkip_noneTriggered_prob`, `serialSkip_anyTriggered_prob`, `serialSkip_firstTriggered_prob`, `sum_firstTriggered_prob` |
| Proposition 2 & Table 1 (`prop:intra_costs`, `main.tex:567-581, 985-993`) | Formalized | `expected_cssSerialCost_eq_intraSubcircuitCost`, `intraSubcircuitCost_closed_form`, `intraSubcircuitCost_half`, `pssIntraSubcircuitCost_le_css` |
| Lemma: Decay of accumulative costs (`main.tex:999-1003`) | Formalized | `SubcircuitDAG`, `SubcircuitDAG.eac`, `SubcircuitDAG.eac_recurrence` |
| Theorem: Upper bound of `EAC(C_final)` (`thm:upper_bound_inter_costs`, `main.tex:1010-1017`) | Formalized | `SubcircuitDAG.revDepth`, `SubcircuitDAG.exists_path_eac_eq`, `SubcircuitDAG.eac_le_weighted_sum` |
| Corollary: Deeper circuits benefit more (`main.tex:1021-1023`) | Formalized | `chainDAG`, `chainDAG_eac_eq`, `chainDAG_relativeCost_eq`, `chainRelativeCost_strictAnti`, `chainRelativeCost_tendsto_zero` |
| Appendix A.1 Prime-implicant search & Remark (`fig:skippable_wires_searching`, `main.tex:947-976`) | Formalized | `Cube`, `IsImplicant`, `IsPrimeImplicant`, `IsUniquePrimeImplicant`, `unique_primeImplicant_skippable`, `primeImplicant_card_one_skippable`, `primeImplicant_card_two_forcesConstant`, `disjTwoPairCircuit_pair01_not_skippable` |
| Definition 3 (`def:security_auxiliary_scheme`, `main.tex:640-649`) | Formalized | `auxSchemeAdvantage`, `AuxSchemeSecure` |
| Hop-2 ciphertext bounds (`main.tex:742, 846, 860`) | Formalized | `dist_uniformCiphertexts_filter_eq`, `advantage_uniformCiphertexts_filter_le`, `untriggered_hop2_advantage_le`, `triggered_hop2_advantage_le`, `combined_hop2_bound_eq`, `negligible_combined_hop2_bound` |
| True gate-hiding input-flip symmetry | Formalized | `flipInputConventional`, `flipInputConventional_topo`, `flipInputConventional_isValid`, `flipInputConventional_evalCirc` |
| Lemma `lem:symmetry_gc` (`main.tex:880-887`) | Refuted (counterexample) | `symDistinguisher`, `symDistinguisher_polyTime`, `not_symmetry_gc`, `refute_symmetry_gc`, `refute_symmetry_gc_pointPermute` |
| Hop 1 of `thm:untriggered_privacy`, `thm:triggered_privacy`, `thm:privacy_with_trigger_state`, `lem:gc_oracle_equiv` (`main.tex:673-872`) | Refuted (counterexample) | `not_ut_simulator_hop1`, `refute_ut_simulator_hop1`, `not_any_topo_simulator_pair_leak`, `refute_any_topo_simulator_pair_leak` |
| Theorem `thm:security_oracle_tau` (`main.tex:900-907`) | Refuted (counterexample) | `not_security_oracle_tau_literal`, `refute_security_oracle_tau_literal`, `not_security_oracle_tau_bayesian`, `refute_security_oracle_tau_bayesian` |
| Corollary `cor:security_ss` (`main.tex:912-915`) | Refuted (counterexample) | `refute_security_ss_prvInd_input`, `refute_security_ss_prvInd_gateHiding`, `skipPrvSimAdversary`, `isPPT_skipPrvSimAdversary`, `refute_security_ss_not_prvSimSecure`, `nonvacuity_patched_pointPermute_refutation` |

## Upstream Reuse

This formalization directly reuses canonical upstream declarations without duplicating them:

- **`CslibFrontier.Crypto.Primitives.Garbling`**: `ConventionalCircuit`, `ValidCircuit`, `Topo`,
  `ValidTopo`, `phiTopo`, `phiCirc`, `Scheme`, `Scheme.IsValid`, `Scheme.Correct`,
  `Scheme.IsCircuitScheme`, `Scheme.IsEfficient`, `Scheme.PrvSimSecure`, `PrvView`, `Query`,
  `PrvIndAdversary`, `prvIndExperiment`, `prvIndAdvantage`, `PrvSimAdversary`, `prvSimExperiment`,
  `prvSimAdvantage`, `garbleWith`, `Garbled.evaluate`, `projectiveEncode`, `projectiveToken`,
  `PointPermute.scheme`, `PointPermute.scheme_isValid`, `PointPermute.scheme_isCircuitScheme`,
  `PointPermute.scheme_isEfficient`, `PseudorandomFunction.prvSim_pointPermute`.
- **`CslibFrontier.Crypto` & `CslibFrontier.Probability` & `Cslib`**: `Game.advantage`,
  `Game.advantage_eq_nndist`, `Game.advantage_triangle`, `Negligible`, `negligible_geometric`,
  `not_negligible_const`, `TwoStage.IsPPT`, `Cslib.ProbComp`, `Cslib.BitString`,
  `Cslib.Probability.PMF.iid`, `Cslib.Probability.PMF.dist_filter`,
  `Cslib.Probability.PMF.dist_bind_le`, `Turing.MultiTapeTM.ComputableInPolyTime`,
  `Turing.MultiTapeTM.Decoder`, `Cslib.Probability.isPPTOn_uniform_bool`.

## Axioms

- Conjecture axioms (`RH` / `GRH`): None.
