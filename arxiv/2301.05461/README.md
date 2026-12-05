# Formalization of arXiv:2301.05461 (*Hypergraph Horn Functions*)

Lean 4 (`v4.36.0`) formalization of K. Bérczi, E. Boros, and K. Makino,
*Hypergraph Horn Functions* (`hypergraph_horn.tex`, `arXiv:2301.05461v1`).

## Source & Attribution

- **Title**: *Hypergraph Horn functions*
- **Author(s)**: Kristóf Bérczi, Endre Boros, Kazuhisa Makino
- **Copyright**: Copyright © 2023 Kristóf Bérczi, Endre Boros, Kazuhisa Makino (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2301.05461 (`arXiv:2301.05461`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Architecture

### PaperLib Infrastructure
- `PaperLib.Combinatorics.Hypergraph.SpernerDuality`: duality operators (`^c`, `^d`, `^{dc}`,
  `^{cd}`), `interClosure`, `unionClosure`, Sperner hypergraphs.
- `PaperLib.Combinatorics.BooleanFunction.HypergraphHorn`: `evalHornCNF`, `IsDefiniteHornCNF`,
  `IsDefiniteHorn`, `minKeys`, `maxNontrivialTrueSets`, `hornClosure`, `forwardChain`, `circularCNF`,
  `IsHypergraphHorn`, `implicateSets`, `hypergraphHornMajorant`, `implicateDual`, and structural
  lemmas (Lemma 1, Lemma 2, Lemma 3, Lemma 6, Lemma 9, Lemma 16).
- `PaperLib.Combinatorics.Matroid.CircuitAxioms`: finite matroid circuit construction
  `Matroid.ofCircuitsOfFinite`.
- `PaperLib.Computability.Complexity.PolynomialTime.*`, `PolynomialDelay`, `PolynomialHierarchy`:
  `ComputableInPolyTime`, `InP`, `PolyDelayEnumerable`, `InCoNP`, `iterUnary`, array/bitvector
  computability combinators.

### Paper Modules (`Papers/arxiv_2301_05461/`)
| Module | Scope (`hypergraph_horn.tex`) | Key Highlights |
| :--- | :--- | :--- |
| `Defs.lean` | Sections 2–5 core combinatorics | `keyRealizers`, `modelRealizers`, `CircuitAxiomC`, `IsMatroidCircuitFamily`, `IsCircularHornImplicate`, `IsUnionGenerator`, `IsMinimalCircularRep`, `pisStep`, `algPIS`, `standardGenerator`, `implicateCoreFun`, `hypergraphUpperClosure`, `IsPotentialImplicateSet`, `potentialImplicateSets`, `coreStep`, `algCore` |
| `ComplexityCarriers.lean` | Section 5 carriers & languages | `FinHornCNF`, `FinHypergraph`, `CoreQuery`, `ImplicateExtQuery`, `PISQuery`, `HornCNFPair`, `bitVec`/`ofBitVec`, `encodeUnary`/`decodeUnary`, 5 decision languages |
| `RealizersAndGenerators.lean` | Sections 2–3 recalls & realizers | Section 2–3 recalls, Lemma 4 disproof & repair, conjunction closure, `standardGenerator` uniqueness, core & duality API |
| `ExamplesBasic.lean` | Section 3 examples (ll. 332–373) | Equivalence-relation 2-uniform example, `Fin 8` Sperner/non-Sperner & non-circular implicate (Example 5), `Fin n × Bool` exponential gap (Example 7) |
| `Encodings.lean` | Section 5 prefix-free codecs | Prefix-free encodings, decoders, exact bit-length formulas, round-trip & injectivity theorems |
| `Characterizations.lean` | Section 4 (ll. 437–574) | Lemma 12, Lemma 13, Lemma 14, Lemma 17, Theorem 11 (6-way/5-way TFAE), Corollary 19, Condition (C) <-> Mathlib `Matroid` |
| `ExamplesSelfDual.lean` | Section 4 example (ll. 579–588) | `Fin 5` self $i$-dual hypergraph Example 20 (`exSelfDualH`), non-Sperner & non-matroidal obstructions |
| `BitvectorAlgebra.lean` | Bitvector primitives | `firstFalseIdx`, `listTake`, `listDrop`, `bv*` bitvector set algebra + `ComputableInPolyTime` |
| `CarrierExtractors.lean` | Carrier extractors & Sperner check | Horn CNF / hypergraph slice extractors, `FinHypergraph.isSpernerBool`, query/pair extractors, output assembly |
| `HornBitvectorOperators.lean` | Bitvector Horn/hypergraph operators | `forwardChain*Vec`, `circForwardChain*Vec`, `coreStepVec`, `algCoreVec`, `pisStepVec`, `algPISVec` + `ComputableInPolyTime` |
| `CoreComputation.lean` | Section 5.1 (ll. 599–626) | Algorithm 1 (`algCore`), Theorem 21 (`ComputableInPolyTime`), `Fin 4` witness |
| `PotentialImplicateSets.lean` | Section 5.3 (ll. 719–763) | Lemma 26, Lemma 27, Algorithm 3 (`algPIS`), Lemma 28 (`ComputableInPolyTime`) |
| `KeyRealizationTheory.lean` | Section 5.3 (ll. 677–715) | Disproofs & repairs for Lemma 23, Lemma 24, Lemma 25 + `Fin 3` witness |
| `Recognition.lean` | Section 5.2 (ll. 629–669) | Algorithm 2 (`recognizeHypergraphHorn`), Theorem 22 (`InP` + construction + bound) |
| `KeyRealizationAlgo.lean` | Section 5.3 (ll. 765–796) | Algorithm 4 (`solveKeyRealization`), Theorem 29 (`InP` + construction + bound) |
| `ImplicateEnumeration.lean` | Section 5.4 (ll. 799–824) | Lemma 30 (`InP` + literal typo disproof), Theorem 31 (`PolyDelayEnumerable` via flashlight search) |
| `SelfImplicateDuality.lean` | Section 5.5 (ll. 826–888) | Theorem 32 (`InP`), Lemma 34, disproofs & repair of Theorem 33, unconditional Corollary 35 (`InCoNP`) |

Umbrella module: `Papers/arxiv_2301_05461.lean` (`Papers.arxiv_2301_05461`).

## Intended-Domain Non-Vacuity Witnesses

All major theorems, realized families, and complexity languages include concrete non-degenerate
witnesses establishing joint satisfiability of hypotheses on genuine objects from the paper's domain:
- `RealizersAndGenerators.lean`: `exists_nontrivial_keyRealizers_and_modelRealizers_fin_three` (`Fin 3`).
- `ExamplesBasic.lean`: `exists_sperner_eq_not_sperner_circularCNF_fin_eight`, `exists_noncircular_hornImplicate_fin_eight`, `exists_beyondUnionHypergraph_sdiff_fin_three`.
- `ExamplesSelfDual.lean`: `exists_nontrivial_selfImplicateDual_fin_five`.
- `CoreComputation.lean`: `algCore_coreWitnessCNF`, `exists_nontrivial_algCore_fin_four`.
- `PotentialImplicateSets.lean`: `exists_nontrivial_algPIS_fin_three`.
- `KeyRealizationTheory.lean`: `exists_nontrivial_minKeys_eq_witness_fin_three`.
- `Recognition.lean`: `nonCircularHypergraphHornWitness_mem`, `notHypergraphHornWitness_not_mem`, `exists_hypergraphHornRecognitionLanguage_witness`.
- `KeyRealizationAlgo.lean`: `posKeyHypergraphFinThree_mem_keyRealizationLanguage`, `negKeyHypergraphFinThree_notMem_keyRealizationLanguage`, `solveKeyRealization_pos_and_neg_fin_three`, `exists_keyRealizationLanguage_witness`.
- `ImplicateEnumeration.lean`: `exists_implicateSetExtLanguage_witness`, `exists_implicateSets_hornCNF_witness`.
- `SelfImplicateDuality.lean`: `exists_nontrivial_selfImplicateDual_iff_witness_fin_five`, `exists_implicateDualMajorantLanguage_witness`, `exists_selfIDualLanguage_witness`.

## Formalization Notes

Every compiled claim in `hypergraph_horn.tex` (`arXiv:2301.05461v1`)
has been formalized under standard Lean axioms. For statements where the literal source text omits a
necessary hypothesis or contains a typographical slip, the formalization provides both a public
standard-Lean-axioms counterexample to the literal formulation and the repaired sharp theorem (along
with all downstream results):

1. **Sperner hypothesis in Lemma 4(a)** (`hypergraph_horn.tex:305-312`, `arXiv:2301.05461v1`):
   Part (a) asserts $\mathcal{K}^{-1}(\mathcal{H}) = \mathcal{M}^{-1}(\mathcal{H}^{dc})$ for an
   arbitrary hypergraph $\mathcal{H} \subseteq 2^V$ (whereas line 303 introduces $\mathcal{K}^{-1}$
   and $\mathcal{M}^{-1}$ for Sperner hypergraphs). On `Fin 2` with the non-Sperner chain
   $\mathcal{H} = \{\{0\}, \{0, 1\}\}$, $\mathcal{H}^{dc} = \{\{1\}\}$ is realized as
   $\mathcal{M}(h)$ by $h = (\{0\} \to 1)$ while $\mathcal{K}(h) = \{\{0\}\} \neq \mathcal{H}$.
   Disproved in `Papers.arxiv_2301_05461.not_keyRealizers_eq_modelRealizers_chain_fin_two` and
   repaired with `IsAntichain (· ⊆ ·) (H : Set (Finset V))` in
   `Papers.arxiv_2301_05461.keyRealizers_eq_modelRealizers_of_isAntichain` (parts (b) and (c) hold
   unconditionally as `Papers.arxiv_2301_05461.boolAnd_mem_keyRealizers` and
   `Papers.arxiv_2301_05461.boolAnd_mem_modelRealizers`).
2. **Nonemptiness hypothesis in Lemmas 23 and 24** (`hypergraph_horn.tex:682-703`, `arXiv:2301.05461v1`):
   Both lemmas omit `K.Nonempty`: for $\mathcal{K} = \emptyset$ on `Fin 2` and $h \equiv \mathrm{true}$,
   both right-hand conditions hold while $\mathcal{K}(h) = \{V\} \neq \emptyset$. Disproved in
   `Papers.arxiv_2301_05461.not_lemma_xop1_without_nonempty_fin_two` and
   `Papers.arxiv_2301_05461.not_lemma_xop2_without_nonempty_fin_two`; repaired with `K.Nonempty` in
   `Papers.arxiv_2301_05461.minKeys_eq_iff_of_isAntichain_of_isDefiniteHorn` and
   `Papers.arxiv_2301_05461.minKeys_eq_iff_of_isAntichain_of_isHypergraphHorn`. Accordingly,
   `Papers.arxiv_2301_05461.solveKeyRealization` rejects empty hypergraphs (which can never realize
   `minKeys h` for any definite Horn `h`, since `Finset.univ` is always a key; see
   `Papers.arxiv_2301_05461.inP_keyRealizationLanguage_all_sperner`).
3. **Hypergraph Horn vs. definite Horn in Lemma 25** (`hypergraph_horn.tex:710-712`, `arXiv:2301.05461v1`):
   The first sentence states realizability as the key set of a *definite Horn* function, whereas the
   proof and second sentence establish realizability as the key set of a *hypergraph Horn* function. On
   `Fin 3`, $\mathcal{K} = \{\{0, 1\}, \{2\}\}$ is nonempty, Sperner, and realized by the definite
   Horn function $(\{2\} \to 0) \wedge (\{2\} \to 1) \wedge (\{0, 1\} \to 2)$, yet admits no
   hypergraph Horn realizer. Disproved in
   `Papers.arxiv_2301_05461.not_l_key_Horn_iff_definite_horn_fin_three` and repaired in
   `Papers.arxiv_2301_05461.exists_isHypergraphHorn_minKeys_eq_iff` and
   `Papers.arxiv_2301_05461.existsUnique_max_minorant_isHypergraphHorn_minKeys_eq`.
4. **Hypotheses in Theorem 33** (`hypergraph_horn.tex:842-849`, `arXiv:2301.05461v1`):
   Sufficiency of (a) and (b) requires both `IsHypergraphHorn h` and `Fintype.card V ≠ 1` (the
   necessity direction holds unconditionally in `Papers.arxiv_2301_05461.selfImplicateDual_imp`).
   On `Fin 1`, $h \equiv \mathrm{true}$ is hypergraph Horn and satisfies (a)–(b) yet
   $h^i(\emptyset) = \mathrm{false} \neq h(\emptyset)$; on `Fin 4`, the definite Horn function with
   true sets $\{\emptyset, \{1\}, \{2\}, \{3\}, V\}$ satisfies (a)–(b) yet $h^i \neq h$. Disproved in
   `Papers.arxiv_2301_05461.erratum_selfIDual_counterexample_fin_one` and
   `Papers.arxiv_2301_05461.erratum_selfIDual_counterexample_fin_four`, and repaired in
   `Papers.arxiv_2301_05461.selfImplicateDual_iff_of_isHypergraphHorn`. Downstream Corollary 35
   remains unconditionally true for all definite Horn CNFs and is proved directly without assuming
   Theorem 33 via counterexample subset verification in
   `Papers.arxiv_2301_05461.inCoNP_selfIDualLanguage` and
   `Papers.arxiv_2301_05461.inCoNP_selfIDualLanguage_definite`.
5. **Typo in Lemma 30** (`hypergraph_horn.tex:808-810`, `arXiv:2301.05461v1`):
   Line 809 prints "$X \subseteq Y$ and $I \cap Y = \emptyset$" instead of "$X \subseteq I$ and
   $I \cap Y = \emptyset$" (cf. the problem box at line 806 and proof at line 812). The literal
   `X ⊆ Y` statement is refuted in `Papers.arxiv_2301_05461.not_t_Q3_solution_literal_typo_fin_two`,
   while the intended `X ⊆ I` statement is formalized in
   `Papers.arxiv_2301_05461.exists_implicateSet_subset_compl_iff`,
   `Papers.arxiv_2301_05461.inP_implicateSetExtLanguage`, and
   `Papers.arxiv_2301_05461.inP_implicateSetExtLanguage_definite`.
6. **Inner-loop pivot update in Algorithms 2 and 4** (`hypergraph_horn.tex:635-656, 767-789`):
   The informal pseudocode writes an inner `for each u ∈ V \ T` loop that appends hyperedges to
   $\mathcal{H}$ before recomputing $T$; to match the proofs' step count and output bounds
   $|\mathcal{H}| \le |V| \cdot |\Psi|$ and $|\mathcal{H}| \le |V| \cdot |\mathcal{K}|$,
   `Papers.arxiv_2301_05461.recognizeHypergraphHorn` and
   `Papers.arxiv_2301_05461.solveKeyRealization` select the least valid pivot per outer `while`
   iteration and recompute $T$ on the next step.
7. **Complexity model** (`hypergraph_horn.tex:621-888`):
   Time-complexity bounds in Section 5 (Theorem 21, Theorem 22, Lemma 28, Theorem 29, Lemma 30,
   Theorem 31, Theorem 32, Corollary 35) are formalized in `PaperLib`'s multi-tape Turing-machine
   complexity framework (`ComputableInPolyTime`, `InP`, `PolyDelayEnumerable`, `InCoNP`), while
   the combinatorial hypergraph size bounds $|\mathcal{H}| \le |V| \cdot |\Psi|$ and
   $|\mathcal{H}| \le |V| \cdot |\mathcal{K}|$ are proved explicitly.
