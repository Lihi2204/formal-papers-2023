# The $\mathsf{AC}^0$-Complexity Of Visibly Pushdown Languages

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Stefan Göller and Nathan Grosshans, *"The $\mathsf{AC}^0$-Complexity Of Visibly Pushdown Languages"* (`arXiv:2302.13116`, Logical Methods in Computer Science, Volume 22, Issue 3, August 6, 2026), proved strictly under standard Lean axioms inside `namespace Papers.arxiv_2302_13116`.

## Source & Attribution

- **Title**: *The $\mathsf{AC}^0$-Complexity Of Visibly Pushdown Languages*
- **Author(s)**: Stefan Göller, Nathan Grosshans
- **Copyright**: Copyright © 2023 Stefan Göller, Nathan Grosshans (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2302.13116 (`arXiv:2302.13116v2`); DOI: https://doi.org/10.46298/lmcs-22(3:5)2026; Logical Methods in Computer Science, Volume 22, Issue 3 (August 6, 2026) lmcs:14165
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** The paper's two open conjectures (`longversion.tex:788`, `longversion.tex:821`) are formalized as explicit `Prop` definitions `ConjectureMain` and `ConjectureAllOrNone`, and the conditional $\mathsf{AC}^0$ decidability result `inAC0_decidable_of_conjectureAllOrNone` takes `(hconj : ConjectureAllOrNone)` as an explicit hypothesis binder.

## Overview

The formalization establishes all compiled definitions, lemmas, propositions, theorems, corollaries, examples, and remarks of `longversion.tex`:

1. **Main Trichotomy (`thm_main`, `classifyDVPA`)**: an effective algorithm that, given any deterministic visibly pushdown automaton (DVPA) $A$, outputs one of three certified outcomes:
   - $L(A) \in \mathsf{AC}^0$ (when $L(A)$ is length-synchronous and quasi-aperiodic);
   - an explicit integer $m \ge 2$ with $\mathsf{MOD}_m \le_{\mathrm{cd}} L(A)$ and hence $L(A) \notin \mathsf{AC}^0$ (when $L(A)$ is not weakly length-synchronous or not quasi-aperiodic);
   - a nonempty list of vertically visibly pushdown grammars $G_1, \dots, G_r$ generating intermediate VPLs with $L(A) \equiv_{\mathrm{cd}} \biguplus_{i=1}^r L(G_i)$, together with explicit positive integers $k \neq l$ satisfying $\mathsf{SM}_{k,l} \le_{\mathrm{cd}} L(A)$.
2. **Complete Dichotomy for $m$-VCAs (`corollary_OCA`, `classifyVCA`, `vca_wls_iff_ls`)**: for every visibly counter automaton with threshold $m$ ($m$-VCA), weak length-synchronicity and length-synchronicity coincide, yielding an effective $\mathsf{AC}^0$ vs. $\mathsf{MOD}_m$-hard dichotomy.
3. **Self-Contained Classical Foundations**: proves Schützenberger's theorem (`aperiodic_preimage_isStarFree`), Straubing's theorem for quasi-aperiodic monoid morphisms in $\mathrm{FO}[+]$ (`quasiAperiodic_monoid_isFOPlus`, `quasiAperiodic_monoid_inAC0`), generalized Barrington's theorem for non-solvable finite monoids (`wordProblem_NC1_hard_of_not_isSolvable`), and effective Parikh's theorem for context-free grammars and DVPAs (`cfgParikhRep_spec`, `dvpaParikhRep_spec`), building directly on upstream `Mathlib`, `TauCeti`, `Cslib`, and `CslibFrontier` (`Cslib.Computability.Languages.SyntacticMonoid`, `CslibFrontier.Computability.Circuit.Boolean.{AC0,ACC0.Basic,Barrington,DepthClasses,Simps,Smolensky,TC0}`, `CslibFrontier.Computability.Circuit.Formula`, `CslibFrontier.Computability.Languages.StarFree`, `CslibFrontier.Logics.SecondOrder.WordMSO.StarFree`, and `TauCeti.LinearAlgebra.Matrix.Rank`).

Constant-depth reducibility $\le_{\mathrm{cd}}$ (`CDReducesBool`, `CDReduces` in `CircuitComplexity.lean`) enforces the truth-table restriction of `longversion.tex:620–632` (`NoOracleToOraclePath`: no directed path from the output of an oracle gate to an input of another oracle gate). Under this truth-table restriction, $\mathsf{EQ}$ is complete for `TC0Poly` ($\{L \mid L \le_{\mathrm{cd}} \mathsf{MAJ}\} \subseteq \mathsf{TC}^0$, used in `prop_not_wls` and `ConjectureMain`; equivalence with full multi-layer $\mathsf{TC}^0$ uses CSV84 constant-depth Turing reducibility), and the modular-hard branches of `thm_main` and `corollary_OCA` directly certify $\mathsf{MOD}_m \le_{\mathrm{cd}} L(A)$ for $m \ge 2$ as stated in `longversion.tex:807–808, 857–858` (equivalent to $\mathsf{ACC}^0(m)$-hardness under CSV84 Turing reducibility allowing oracle-to-oracle paths, though distinct under strict truth-table reducibility).

## Module Structure

All declarations live in `namespace Papers.arxiv_2302_13116` across the modules in `Papers/arxiv_2302_13116/`:

- **Core Definitions & $\mathrm{Ext}$-Algebras**: `Defs`, `ExtAlgebra`, `ExtRecognition`
- **Circuit Complexity, Monoids & Word Logic**: `CircuitComplexity`, `CircuitBenchmarks`, `BarringtonGeneral`, `FiniteMonoids`, `Schutzenberger`, `WordFO`, `Straubing`
- **Synchronicity, Nesting Depth & Quasi-Aperiodicity**: `Pumping`, `Synchronicity`, `NestingQuasi`, `QuasiAperiodic`, `VertVPCorr`
- **Parikh, Diophantine & Syntactic Effectivity**: `Diophantine`, `Parikh`, `DVPAParikh`, `SyntacticEffectivity`, `EffectivityLe`, `MirrorDuality`, `Effectivity`
- **Circuit Lower Bounds**: `LowerBoundsBase`, `MatchingRel`, `LowerBoundsElem`, `LowerBounds`
- **$\mathsf{AC}^0$ Upper Bound**: `MatchingVerif`, `PigeonHeight`, `EvalLanguages`, `SyncElemMatching`, `ApproxMatchingRel`, `ApproxMatching`, `UpperBoundSem`, `UpperBoundDecomp`, `UpperBoundChi`, `UpperBoundAC0`
- **Intermediate Case & $\mathsf{SM}_{k,l}$ Reductions**: `IntermediateColorDefs`, `IntermediateOracle`, `IntermediateColor`, `IntermediateGram`, `IntermediateHill`, `IntermediateRedBase`, `IntermediateApprox`, `OracleChi`, `OracleChiBar`, `OracleEval`, `IntermediateUncolor`, `IntermediateRed`, `IntermediateMain`, `IntermediateSM`, `IntermediateSMBit`, `IntermediateSMEff`
- **Main Results, Examples & Witnesses**: `MainResults`, `ExamplesSM`, `RemarkNotWeakly`, `HeadlineWitnesses`

## Statement Mapping

| Source item (`longversion.tex`) | Lean declaration(s) in `Papers.arxiv_2302_13116` | Module |
| :--- | :--- | :--- |
| Defs (well-matched words, DVPA, VCA, synchronicity, quasi-counterfree, intermediate VPL, $\mathsf{SM}_{k,l}$) | `VPAlphabet`, `WellMatched`, `DVPA`, `VCA`, `IsWeaklyLengthSynchronousSet`, `IsLengthSynchronousSet`, `QuasiCounterfree`, `VertVPGrammar`, `IntermediateVPL`, `smLang` | `Defs` |
| Example `example SM` (L732) | `smLang_intermediate`, `smLang_isVPL`, `smLang_quasiCounterfree` | `ExamplesSM` |
| Remark `remark simple grammar` (L762) | `VertVPGrammar.isOneTurnLang` | `Defs` |
| Conjectures (L788, L821) | `ConjectureMain`, `ConjectureAllOrNone`, `inAC0_decidable_of_conjectureAllOrNone` | `MainResults` |
| **Theorem `thm main`** (L803) | `classifyDVPA`, `thm_main` | `MainResults` |
| **Corollary `corollary OCA`** (L855) | `vcaToDVPA`, `VCAMonoid`, `vcaMonoidHom`, `vca_wls_iff_ls`, `classifyVCA`, `corollary_OCA` | `MainResults` |
| Lemma `lemma ext` (L1046) | `stairFactor`, `stairFactor_toContext`, `stairFactorization_unique` | `ExtAlgebra` |
| Proposition `ptn:Freeness_Ext-algebras` (L1137) | `freeExtHomOfGenerators`, `freeExtHom_unique`, `extFn_injective_iff`, `freeness_extMon` | `ExtAlgebra`, `ExtRecognition` |
| Remark on multiplication axiom (L1334) | `freeness_without_mul_axiom_nonunique` | `ExtRecognition` |
| Example `example L2` (L1374) & running example (L2505) | `sm12ExtAlgebra`, `sm12_card_R`, `sm12_card_O`, `example_L2_recognizes_sm12`, `sm12_weaklyLengthSynchronous`, `sm12_not_lengthSynchronous` | `ExamplesSM` |
| Lemmas `lem:Ext_algebras_congruence_quotient` (L1505), `lem:Division_and_recognisability` (L1619), `lem:Surjective_recognition` (L1749), `lem:Factorization_surjective_recognition` (L1846) | `ExtCongruence.quotient`, `ExtCongruence.quotHom_surjective`, `Recognizes.of_divides`, `RecognizesVia.surjective_subExtAlgebra`, `RecognizesVia.iff_factors_syntactic` | `ExtRecognition` |
| Proposition `prop:syntactic:recognizes` (L1916) | `recognizes_iff_syntactic_divides` | `ExtRecognition` |
| Theorem `thm:vpl:ext` (L1960) | `dvpaExtHom_recognizes`, `extAlgebraToDVPA_language`, `isVPL_iff_recognizedByFiniteExtAlgebra` | `ExtRecognition` |
| Lemma `lem:Ext_pumping` (L2227) | `ext_pumping_left`, `ext_pumping_right` | `Pumping` |
| Lemmas `lem:Weak_length-synchronicity_subsemigroups` (L2387), `lem:Length-synchronicity_subsemigroups` (L2538) | `weaklyLengthSynchronous_biUnion_of_subsemigroup`, `lengthSynchronous_biUnion_of_subsemigroup` | `Synchronicity` |
| Propositions `ptn:Weak_length-synchronicity_equivalence` (L2443), `ptn:hill_small` (L2473), `prop length synchronous` (L2607), `ptn:Length-synchronicity_equivalences` (L2632) | `isWeaklyLengthSynchronousHom_iff_stabCtx`, `stairFactor_hills_le_of_weaklyLengthSynchronous`, `isLengthSynchronousHom_iff_stabCtx`, `stabCtx_lengthSynchronous_iff_approx` | `Synchronicity` |
| Proposition `prop correspondence` (L2808) | `vertVPGrammar_lengthSynchronous_iff`, `vertVPGrammar_weaklyLengthSynchronous_iff` | `VertVPCorr` |
| Proposition `ptn:Bounded_nesting-depth` (L2991), Lemmas `lem:Maximal_stair_factorization` (L3019), `L nesting induction` (L3078) | `bounded_nestingDepth_of_weaklyLengthSynchronous`, `exists_nestingMaximalStair`, `nestingMaximalStair_exists_drop` | `NestingQuasi` |
| Proposition `prop quasi-counterfree` (L3173) | `quasiCounterfree_iff_isQuasiAperiodicVPL` | `QuasiAperiodic` |
| Proposition `prop effectivity` (L3256) | `prop_effectivity` | `Effectivity` |
| Lemma `lemma reduction element` (L3366) | `preimageR_cdReduces_of_not_wls`, `langOfElem_cdReduces_of_not_wls`, `langOfElem_cdReduces` | `LowerBoundsElem`, `IntermediateApprox` |
| Propositions `prop not wls` (L3438), `prop notAC0` (L3512), `prop notsolvable` (L3610) | `prop_not_wls`, `prop_notAC0_exists`, `computeModPrime_spec`, `prop_notsolvable` | `LowerBoundsBase`, `LowerBounds` |
| **Theorem `thm:Length-sync_and_quasi-aperiodic`** (L3666) | `lengthSynchronous_and_quasiAperiodic_inFOPlus`, `lengthSynchronous_and_quasiAperiodic_inAC0` | `UpperBoundAC0` |
| Lemmas `lem:Finite_Ext-algebra_morphisms_stability` (L3865), `lemma quasi` (L3933) | `ext_morphism_stability`, `evalHorizVerifLang_quasiAperiodic`, `evalVertVerifLang_quasiAperiodic` | `MatchingVerif` |
| Proposition `ptn:Quasi-aperiodicity_eval_languages` (L4070) | `evalHorizLang_quasiAperiodic`, `evalVertLang_quasiAperiodic` | `EvalLanguages` |
| Remark `remark not weakly` (L4310) | `remarkNotWeaklyGrammar`, `remarkNotWeaklyLang`, `remark_not_weakly` | `RemarkNotWeakly` |
| Proposition `ptn:Approximate_matching_length-sync` (L4376), Lemma `lem:Synchronous_element_matching` (L4395), Claim `claim pigeon` (L4552) | `approxMatching_of_lengthSynchronous`, `synchronous_element_matching`, `claim_pigeon` | `ApproxMatching`, `SyncElemMatching`, `PigeonHeight` |
| Proposition `ptn:Eval_languages_and_bounded_nesting-depth` (L5048) | `eval_languages_and_bounded_nestingDepth` | `UpperBoundAC0` |
| **Theorem `thm equiv union`** (L5506) | `computeIntermediateGrammars`, `thm_equiv_union` | `IntermediateMain` |
| Lemmas `L intermediate N` (L5704), `L uncolor` (L5950), `L color` (L5997), `L to old` (L6083), `L main intermediate` (L6121) | `lemma_intermediate_N`, `langNe_cdReduces_langMe`, `langMe_cdReduces_langNe`, `langMe_cdReduces_biUnion_langOfElem`, `lang_cdReduces_biUnion_langMe` | `IntermediateGram`, `IntermediateUncolor`, `IntermediateRed`, `IntermediateRedBase`, `IntermediateMain` |
| **Proposition `prop SM lowerbound`** (L6482) | `smLang_cdReduces_langOfElem`, `computeSMParams`, `prop_SM_lowerbound` | `IntermediateSMEff` |
| Effectivity proofs: `prop ext alg` (L6926), Claim (L6966), `prop quasi` (L7141), `lemma Le` (L7156), `lemma semilinear` (L7335), `prop length effectivity` (L7412), `lemma collinear` (L7432), `prop weakly length effectivity` (L7533), `lemma Ke` (L7562) | `computedSyntactic_iso`, `decideExtAlgEquiv_iff`, `decideQuasiAperiodic_spec`, `dvpaLe_language`, `dvpaParikhRep_spec`, `decideLengthSynchronous_spec`, `decideCollinear2_spec`, `decideWeaklyLengthSynchronous_iff`, `dvpaKe_language` | `SyntacticEffectivity`, `EffectivityLe`, `DVPAParikh`, `Diophantine`, `Effectivity` |

## Non-Degenerate Headline Witnesses

`HeadlineWitnesses` provides five concrete intended-domain joint-hypothesis witnesses inhabiting every branch of `thm_main` and `corollary_OCA`:

- `witness_corollary_OCA_inAC0` and `witness_thm_main_inAC0`: the 0-VCA `oneTurnDyckVCA` accepting the infinite non-regular language $\{a^n b^n \mid n \ge 0\}$ exercises the `.inAC0` branch of both `classifyVCA` and `classifyDVPA`.
- `witness_corollary_OCA_modHard` and `witness_thm_main_modHard`: the 0-VCA `parityVCA` over `{a (call), b (ret), c (int), d (int)}` accepting well-matched words with an even number of `c`'s exercises the `.modHard` branch of both `classifyVCA` and `classifyDVPA`.
- `witness_thm_main_intermediate`: `sm12DVPA` recognizing $\mathsf{SM}_{1,2}$ exercises the `.intermediate` branch of `classifyDVPA`.

## Formalization Notes

Three minor technical points in the compiled text of `arXiv:2302.13116` (`longversion.tex`) required slight sharpening during formalization; each is documented with a compiling Lean witness under standard Lean axioms together with the sharp repaired statement used in the downstream proofs:

1. **Unary-internal edge case in `ptn:Freeness_Ext-algebras` and `lem:Division_and_recognisability` (`longversion.tex:1137–1148`, `1619–1624`)**:
   When a visibly pushdown alphabet has a single internal letter $c$ and no matching call-return pair ($\Sigma^\triangle \cong (\mathbb{N}, +, 0)$), the evaluation map $\mathrm{ext} : \mathrm{Con}(\Sigma) \to \mathrm{ExtMon}(\Sigma^\triangle)$ identifies $(c, \varepsilon)$ and $(\varepsilon, c)$, so $(\Sigma^\triangle, \mathrm{ExtMon}(\Sigma^\triangle))$ is not literally free on $\Sigma_{\mathrm{int}}$ (`freeness_false_unary_int` in `ExtRecognition.lean`) and division of $\mathrm{Ext}$-algebras does not preserve recognition by $(\Sigma^\triangle, \mathrm{ExtMon}(\Sigma^\triangle))$ (`division_recognizes_false_unary_int`). The sharp condition for injectivity of $\mathrm{ext}$ and freeness of `extMon` is `IsNonUnaryInternal V` (`extFn_injective_iff`, `freeness_extMon`). Formalizing the universal algebra directly on `Context V` (`FreeExtHom`) holds unconditionally for every visibly pushdown alphabet, so `Recognizes.of_divides`, `recognizes_iff_syntactic_divides`, and all downstream results hold without alphabet restrictions.

2. **Well-matchedness guard in the proof of Lemma `lemma reduction element` (`longversion.tex:3394–3399`, `3424–3429`)**:
   In the proof of Lemma `lemma reduction element`, the equivalences characterizing $w \in \varphi_L^{-1}(r)$ and $u\#v \in L_e$ omit an explicit check that $w \in \Sigma^\triangle$ (respectively, $(u, v) \in \mathrm{Con}(\Sigma)$). Theorem `lemma_reduction_element_proof_counterexample` (`LowerBoundsElem.lean`) exhibits a 3-letter VPL $L = \{w \in \Sigma^\triangle \mid c \in w \text{ and every } c \text{ occurs at height} \ge 1\}$ and a non-well-matched word $w = bacba \notin \Sigma^\triangle$ that is indistinguishable from the reachable well-matched word $c$ under every context $(u, v) \in \mathrm{Con}(\Sigma)$. The statement of Lemma `lemma reduction element` itself remains true and is proved unconditionally for every VPL via `langOfElem_cdReduces_of_not_wls` (reducing well-matchedness to `eqLang` when $L$ is not weakly length-synchronous) and `langOfElem_cdReduces` (using `approxMatching_oracle_of_wls` when $L$ is weakly length-synchronous).

3. **Third component of $\odot_{\mathcal{M}}$ in the proof of Corollary `corollary OCA` (`longversion.tex:6800–6801`)**:
   The printed multiplication rule for the finite transition monoid $\mathcal{M}$ in Section 5.5 writes the third component of $(j, f, g) \odot_{\mathcal{M}} (j', f', g')$ as $g_{\min(i+j, m)} \circ g'_{\min(i+j+j', m)}$ (`paperVCAMul` in `ExamplesSM.lean`), which is neither right-unital (`paperVCAMul_not_right_id`) nor associative (`paperVCAMul_not_assoc`). Using the intended backward-composition index $g_i \circ g'_{\min(i+j, m)}$ (`VCAMonoid` in `MainResults.lean`) makes $\mathcal{M}$ a genuine associative finite monoid and `vcaMonoidHom` a monoid homomorphism, yielding full proofs of `vca_wls_iff_ls` and `corollary_OCA`.

Additionally, `CDReducesBool` and `CDReduces` enforce the truth-table restriction of `longversion.tex:620–632` (`NoOracleToOraclePath`: no directed path from an oracle gate output to another oracle gate input). Under this restriction, `CDReducesBool` remains reflexive and transitive, $\mathsf{EQ}$ is complete for `TC0Poly` ($\{L \mid L \le_{\mathrm{cd}} \mathsf{MAJ}\} \subseteq \mathsf{TC}^0$) rather than full multi-layer $\mathsf{TC}^0$ (`prop_not_wls`, `ConjectureMain`), and the modular-hard branches of `thm_main` and `corollary_OCA` certify $\mathsf{MOD}_m \le_{\mathrm{cd}} L(A)$ verbatim as in `longversion.tex:807–808, 857–858`.
