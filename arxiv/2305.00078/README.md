# Forward Limit Sets of Semigroups of Substitutions

Lean 4 formalization of *Forward limit sets of semigroups of substitutions* by Ibai Aedo, Uwe Grimm,
and Ian Short (`arXiv:2305.00078v1`). All sound definitions, lemmas, propositions, theorems,
corollaries, and concrete examples across Sections 1–10 are proved in Lean 4 under standard Lean
axioms, while Section 10, Theorem 10.5 is refuted as stated and paired with its sharp expansion
repair (see `## Formalization Notes` and `## Refuted Key Results`).

## Source & Attribution

- **Title**: *Forward limit sets of semigroups of substitutions*
- **Authors**: Ibai Aedo, Uwe Grimm, and Ian Short
- **Source**: https://arxiv.org/abs/2305.00078 (`arXiv:2305.00078v1`, submitted 2023-04-28)
- **Copyright**: Copyright © 2023 Ibai Aedo, Uwe Grimm, and Ian Short. Retained under the source
  license.
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`,
  https://creativecommons.org/licenses/by/4.0/,
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The source work is provided "as-is" without warranties of any kind,
  as set forth in Section 5 of CC BY 4.0.
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2305_00078.lean` and
  `Papers/arxiv_2305_00078/*.lean`) together with `README.md` constitute an AI-generated
  formalization adapted from the `arXiv:2305.00078v1` preprint.
- **Non-Endorsement**: No endorsement by the original authors is implied.

## Formalization Notes

- **Section 10, Lemma 10.3 (`main.tex:873–877`, `arXiv:2305.00078v1`) and Theorem 10.5
  (`main.tex:895–897`, `arXiv:2305.00078v1`; cf. Section 1, `main.tex:230`)**:
  Section 1 (`main.tex:230`) specifies candidate sets as "closed, $S$-invariant and shift invariant
  non-empty subsets of $\mathscr{A}^{\mathbb{N}}$" (matching the opening step "Choose $x \in X$" in
  the proof of Lemma 10.3 at `main.tex:877`; formalized with explicit `X.Nonempty` in
  `Papers.arxiv_2305_00078.semigroupHullOf_subset`), and Section 10 defines irreducibility at
  `main.tex:871` without requiring any expanding generator (and without fixed-letter-freeness). Under
  all standing assumptions ($\lvert \mathscr{A} \rvert \ge 2$ at `main.tex:236` and finite
  non-empty generating set $\mathscr{F}$ at `main.tex:244`), purely permutative irreducible
  semigroups have $\Lambda = \emptyset$ and $\Omega = \emptyset$, and their non-empty invariant
  poset has no least element. In particular, the letter-swap substitution
  `Papers.arxiv_2305_00078.letterSwapSubst` ($h(0) = 1, h(1) = 0$ on `Bool`) generates an
  irreducible semigroup $S = \langle h \rangle = \{h, \mathrm{id}\}$ with $\Lambda = \emptyset$ and
  $\Omega = \emptyset$, refuting the unguarded Theorem 10.5 statement under all standing and local
  hypotheses (`Papers.arxiv_2305_00078.not_forall_isLeast_semigroupHull`,
  `Papers.arxiv_2305_00078.isIrreducibleSemigroup_closure_letterSwapSubst`,
  `Papers.arxiv_2305_00078.semigroupHull_closure_letterSwapSubst_eq_empty`,
  `Papers.arxiv_2305_00078.not_isLeast_semigroupHull_closure_letterSwapSubst`), and its invariant
  poset contains disjoint members $\{0^\infty, 1^\infty\}$ and $\{(01)^\infty, (10)^\infty\}$
  (`Papers.arxiv_2305_00078.not_exists_isLeast_closure_letterSwapSubst`). Unconditionally for any
  irreducible $S$, $\Omega$ is closed, $S$-invariant, shift-invariant, and contained in every
  non-empty closed $S$-invariant and shift-invariant subset
  (`Papers.arxiv_2305_00078.semigroupHull_isClosed_invariant_and_subset`), and
  $\Omega \ne \emptyset \iff \exists f \in S, \exists a \in \mathscr{A}, \lvert f(a) \rvert \ge 2$
  (`Papers.arxiv_2305_00078.nonempty_semigroupHull_iff_exists_two_le_length`,
  `Papers.arxiv_2305_00078.nonempty_semigroupHull_closure_iff_exists_two_le_length`), under which
  `Papers.arxiv_2305_00078.isLeast_semigroupHull` and
  `Papers.arxiv_2305_00078.isLeast_semigroupHull_closure` establish the sharp `IsLeast`
  conclusion (verified non-vacuous by
  `Papers.arxiv_2305_00078.exists_nonvacuous_isLeast_semigroupHull_closure`; covers both
  fixed-letter-free semigroups and semigroups mixing permutations with expanding generators such as
  the Sturmian semigroup $\langle f, g, h \rangle$ of `main.tex:102–120`).

## Refuted Key Results

- **Theorem 10.5 (`main.tex:895–897`, `arXiv:2305.00078v1`)**:
  Refuted under all standing and local hypotheses by
  `Papers.arxiv_2305_00078.not_forall_isLeast_semigroupHull` (instantiated on
  `Papers.arxiv_2305_00078.letterSwapSubst` in
  `Papers.arxiv_2305_00078.not_isLeast_semigroupHull_closure_letterSwapSubst` and
  `Papers.arxiv_2305_00078.not_exists_isLeast_closure_letterSwapSubst` under standard Lean axioms
  only). Downstream claims depending on refuted Theorem 10.5: None (Theorem 10.5 is the final
  theorem of `arXiv:2305.00078v1`).

## Mathematical Scope

This formalization covers all sound definitions, lemmas, propositions, theorems, corollaries, and
concrete examples across Sections 1–10 of `arXiv:2305.00078v1` inside
`namespace Papers.arxiv_2305_00078` (building on reusable paper-independent foundations in
`PaperLib`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero
custom axioms and zero megatheorems, together with the Theorem 10.5 disproof and sharp expansion
repair documented above:

1. **Extended word metric space and substitution semigroups** (Sections 1–2):
   The disjoint union $\widetilde{\mathscr{A}} = \mathscr{A}^+ \cup \mathscr{A}^{\mathbb{N}}$
   (`Combinatorics.WordExt A`, aliased in `Papers.arxiv_2305_00078.WordExt`) of nonempty finite
   words (`FreeSemigroup A`) and one-sided infinite words (`ℕ → A`), equipped with its complete
   (and, for finite alphabets, compact) dyadic ultrametric $d(u, v) = 1 / 2^{n - 1}$; non-erasing
   morphisms (`Combinatorics.Substitution A`, aliased as
   `Papers.arxiv_2305_00078.Substitution`) and generated semigroups (`Subsemigroup.closure F`);
   forward limit sets $\Lambda(A) = \overline{S(A)} \setminus S(A)$
   (`Papers.arxiv_2305_00078.forwardLimitSetOf`, `forwardLimitSet`, `infForwardLimitSetOf`,
   `infForwardLimitSet`); and the first-letter directed multigraph $G_{\mathscr{F}}$
   (`FirstLetterVertex F`) with its strongly connected and terminal components (`isFirstLetterSCC_figC_iff`,
   `isTerminalFirstLetterSCC_figC_iff`).
2. **Fixed-letter-free growth criterion** (Section 3):
   Subsequence prefix/suffix factorization (`Combinatorics.exists_subseq_prefix_mul`,
   `Combinatorics.exists_subseq_mul_reverse_prefix`), fixed-word vs. fixed-letter equivalence
   (`Substitution.exists_fixed_letter_iff_exists_fixed_word`), and the equivalence between the
   fixed-letter-free property of a finitely generated substitution semigroup and uniform divergence
   $\min \{ \lvert f_1 \circ \dots \circ f_n(a) \rvert : f_i \in \mathscr{F} \} \to \infty$
   (`Papers.arxiv_2305_00078.isFixedLetterFreeSemigroup_closure_iff_tendsto_minWordImageLength`).
3. **s-Adic, invariant-set, and fixed-point characterizations** (Sections 4–7):
   - $\Lambda = \text{s-adic limits of }\mathscr{F}$ (`infForwardLimitSet_eq_sAdicLimitSet`,
     Theorem 1.1) together with the fixed-letter sharpness counterexample
     (`infForwardLimitSet_fixedLetterEx_ne_sAdicLimitSet`).
   - Closed and strongly $S$-invariant subsets of $\mathscr{A}^{\mathbb{N}}$ coincide with forward
     limit sets $\Lambda(\pi_1(X))$ (`isClosed_and_isStronglySemigroupInvariant_iff_exists`,
     Theorem 1.2; `isClosed_and_isStronglySemigroupInvariant_iff_eq_firstLetters`, Theorem 6.5),
     making $\Lambda$ the greatest closed and strongly $S$-invariant subset
     (`subset_infForwardLimitSet_of_isClosed_of_isStronglySemigroupInvariant`, Corollary 1.3).
   - Minimal nonempty closed $S$-invariant subsets coincide with forward limit sets of terminal
     components of $G_{\mathscr{F}}$ (`isMinimalClosedSemigroupInvariant_iff_exists_terminalSCC`,
     Theorem 6.7), illustrated on the five-letter example (`isFirstLetterSCC_figC_iff`,
     `isTerminalFirstLetterSCC_figC_iff`).
   - Fixed-point orbit closure $\Lambda = \overline{S(\mathrm{fix}(S))}$
     (`forwardLimitSet_eq_closure_semigroupOrbit_fixedPoints`, Theorem 1.4).
4. **Uncountability, concrete examples, and logarithmic Hausdorff dimension** (Sections 1, 8–9):
   - Uncountability of $\Lambda$ under prefix-freeness on distinct letters and existence of two
     fixed points sharing a first letter (`uncountable_forwardLimitSet`, Theorem 1.5), instantiated
     on the Fibonacci/Sturmian substitution semigroups (`uncountable_sturmian_forwardLimitSet`),
     alongside the Section 1 Thue–Morse (`forwardLimitSet_closure_thueMorse_eq`), non-injective
     two-point (`forwardLimitSet_closure_nonInjEx_eq`), and three-letter countably infinite
     (`forwardLimitSet_closure_figD_eq`, `countable_forwardLimitSet_closure_figD`,
     `infinite_forwardLimitSet_closure_figD`) limit-set classifications.
   - General logarithmic Hausdorff dimension (`MeasureTheory.logDimH` in
     `PaperLib/MeasureTheory/Geometric/LogHausdorffDimension.lean`), the upper bound
     $\dim_{\mathrm{LH}}(\Lambda) \le \log_r s$ (`logDimH_forwardLimitSet_le`, Theorem 1.6
     Part 1) with its length-2 Fibonacci application
     (`logDimH_forwardLimitSet_closure_fibDimPair_le`), and attainment of $\log_r s$ for all
     $r > 1$ and $1 \le s \le \lvert \mathscr{A} \rvert^{r - 1}$ when $\lvert \mathscr{A} \rvert \ge 2$
     (`exists_semigroup_logDimH_forwardLimitSet_eq`, Theorem 1.6 Part 2).
5. **Hull of a substitution semigroup** (Section 10):
   The shift action (`SymbolicDynamics.FullShift.shift 1`) on $\mathscr{A}^{\mathbb{N}}$, letter
   hulls $\Omega(a)$ and full hull $\Omega$ (`semigroupHullOf`, `semigroupHull`), equality
   $\Omega(a) = \Omega(b)$ for irreducible semigroups (`semigroupHullOf_eq`, Corollary 10.4),
   unconditional containment $\Omega \subseteq X$ (`semigroupHull_isClosed_invariant_and_subset`),
   the sharp nonemptiness equivalence (`nonempty_semigroupHull_iff_exists_two_le_length`), the
   repaired `IsLeast` theorem (`isLeast_semigroupHull`, `isLeast_semigroupHull_closure`), and the
   Theorem 10.5 disproof (`not_forall_isLeast_semigroupHull`,
   `not_isLeast_semigroupHull_closure_letterSwapSubst`).

## Section-to-Module Mapping

| Paper Section | Module | Key Declarations |
| :--- | :--- | :--- |
| Foundational extended words & substitutions (Sections 2–4, 7–8, 10) | `PaperLib/Combinatorics/Words/ExtendedWord.lean`, `PaperLib/Combinatorics/Words/NonErasingSubstitution.lean` | `Combinatorics.WordExt`, `Combinatorics.exists_subseq_prefix_mul`, `Combinatorics.Substitution`, `Combinatorics.Substitution.injective_actExt_of_prefixFree`, `Combinatorics.Substitution.existsUnique_fixed_actInf`, `Combinatorics.Substitution.exists_pos_shift_iterate_actInf` |
| Foundational sequence metric & log Hausdorff dimension (Sections 2, 9) | `PaperLib/Topology/Instances/SequenceMetric.lean`, `PaperLib/MeasureTheory/Geometric/LogHausdorffDimension.lean` | `PiNat.ediam_wordCylinder_piNatMetricSpace`, `PiNat.isTopologicalBasis_wordCylinder`, `MeasureTheory.logHausdorffGauge`, `MeasureTheory.logHausdorffMeasure`, `MeasureTheory.logDimH` |
| Sections 1–4: Definitions, growth criterion & basic limit-set properties | `Papers/arxiv_2305_00078/Defs.lean`, `Papers/arxiv_2305_00078/BasicLimitSets.lean` | `Papers.arxiv_2305_00078.forwardLimitSetOf`, `forwardLimitSet`, `FirstLetterVertex`, `IsTerminalFirstLetterSCC`, `isFixedLetterFreeSemigroup_closure_iff_tendsto_minWordImageLength`, `actExt_mem_forwardLimitSetOf`, `forwardLimitSetOf_eq_biUnion` |
| Sections 1, 2, 4, 6: First-letter walks, strongly invariant & minimal sets, Figure 2.1 (five-letter example) | `Papers/arxiv_2305_00078/InvarianceAndComponents.lean` | `infForwardLimitSetOf_singleton_subset_of_walk`, `eq_infForwardLimitSetOf_firstLetters`, `isStronglySemigroupInvariant_infForwardLimitSetOf_singleton`, `mem_infForwardLimitSet_iff_exists_backward_orbit`, `isClosed_and_isStronglySemigroupInvariant_iff_exists`, `isMinimalClosedSemigroupInvariant_iff_exists_terminalSCC`, `isFirstLetterSCC_figC_iff`, `isTerminalFirstLetterSCC_figC_iff` |
| Sections 1, 5, 7: $s$-adic limits, fixed-letter counterexample & fixed-point closures | `Papers/arxiv_2305_00078/SAdicAndFixedPoints.lean` | `infForwardLimitSet_eq_sAdicLimitSet`, `exists_letter_and_seq_tendsto_of_mem_infForwardLimitSet`, `infForwardLimitSet_fixedLetterEx_ne_sAdicLimitSet`, `mem_closure_semigroupFixedPoints_of_subseq_tendsto`, `exists_repeated_coord_subseq`, `forwardLimitSet_eq_closure_semigroupOrbit_fixedPoints` |
| Sections 1, 8: Uncountability, Sturmian & Thue–Morse examples | `Papers/arxiv_2305_00078/CardinalityAndExamples.lean` | `uncountable_forwardLimitSet`, `uncountable_sturmian_forwardLimitSet`, `forwardLimitSet_closure_thueMorse_eq` |
| Section 1: Non-injective & three-letter (Figure 1.3) countably infinite examples | `Papers/arxiv_2305_00078/CountableExamples.lean` | `forwardLimitSet_closure_nonInjEx_eq`, `forwardLimitSet_closure_figD_eq`, `countable_forwardLimitSet_closure_figD`, `infinite_forwardLimitSet_closure_figD` |
| Sections 1, 9: Logarithmic Hausdorff dimension upper bound & attainment | `Papers/arxiv_2305_00078/HausdorffDimensionUpper.lean`, `Papers/arxiv_2305_00078/HausdorffDimensionLower.lean` | `pow_substSetLength_le_length_evalSubstWord`, `logDimH_forwardLimitSet_le`, `logDimH_forwardLimitSet_closure_fibDimPair_le`, `evalSubstWord_injective_of_firstLetter_id_of_length_eq`, `exists_semigroup_logDimH_forwardLimitSet_eq` |
| Section 10: Semigroup hull, Theorem 10.5 disproof & sharp `IsLeast` repair | `Papers/arxiv_2305_00078/Hull.lean` | `semigroupHullOf`, `semigroupHull`, `semigroupHullOf_eq`, `nonempty_semigroupHull_iff_exists_two_le_length`, `isLeast_semigroupHull`, `isLeast_semigroupHull_closure`, `not_forall_isLeast_semigroupHull`, `not_isLeast_semigroupHull_closure_letterSwapSubst`, `exists_nonvacuous_isLeast_semigroupHull_closure` |
