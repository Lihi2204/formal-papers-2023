# `arxiv-2311.17931` — *Model Theory of Ultrafinitism II: Deconstructing the Term Model (First Draft)*

This Lean 4 formalization covers Mirco A. Mannucci, *Model Theory of Ultrafinitism II:
Deconstructing the Term Model (First Draft)* (`arXiv:2311.17931v1`, `main.tex`).

All definitions, sound theorems (including Esenin-Volpin frames, forcing semantics, monotonicity,
$k$-consistency, bi-theories, canonical model structure, Graham arithmetic $\mathcal{G}$ and
$GRAHAM(g_{64})$, Figure 1, feasible set theory `FIZF` and Figure 2, depth-derived fuzzy truth
values, and the chain-of-inaccessibles hierarchy), and formal countermodels disproving the paper's
four refuted claims in Section 3 are formalized and checked strictly **under standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s. Because `Lemma 2 (Soundness)`,
`Lemma 3 (Saturation Lemma)`, `Lemma 4 (Main Semantic Lemma)`, and `Theorem 1 (Completeness)` in
Section 3 are mathematically false as stated under standard assumptions, each is formally disproved
in `namespace Papers.arxiv_2311_17931` rather than proved conditionally.

## Source & Attribution

- **Title**: *Model Theory of Ultrafinitism II: Deconstructing the Term Model (First Draft)*
- **Author(s)**: Mirco A. Mannucci
- **Copyright**: Copyright © 2023 Mirco A. Mannucci (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2311.17931 (`arXiv:2311.17931v1`); arXiv math.LO (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Refuted Key Results

- `Lemma 2 (main.tex:212)` (*Soundness*): disproved across all proof complexity measures by `Papers.arxiv_2311_17931.soundness_refutation`, `Papers.arxiv_2311_17931.soundness_depth_refutation`, and `Papers.arxiv_2311_17931.soundness_size_refutation`, with `Papers.arxiv_2311_17931.going_deeper_refutation` refuting Section 3.3 (`arXiv:2311.17931v1`; see [Formalization Notes](#formalization-notes)).
- `Lemma 3 (main.tex:288)` (*Saturation Lemma*): disproved for every `m ≥ 5` by `Papers.arxiv_2311_17931.saturation_refutation` and `Papers.arxiv_2311_17931.saturation_refutation_size` via `chainSeedBiTheory` (`arXiv:2311.17931v1`; see [Formalization Notes](#formalization-notes)).
- `Lemma 4 (main.tex:301)` (*Main Semantic Lemma*): disproved for arbitrary sentences by `Papers.arxiv_2311_17931.mainSemantic_unbounded_refutation` and for `m-CF` sentences by `Papers.arxiv_2311_17931.mainSemantic_bounded_refutation`, alongside `Papers.arxiv_2311_17931.canonicalRel_not_tree` (`arXiv:2311.17931v1`; see [Formalization Notes](#formalization-notes)).
- `Theorem 1 (main.tex:356)` (*Completeness*): disproved under both $k$-validity and bounded-depth validity by `Papers.arxiv_2311_17931.completeness_kForces_refutation` and `Papers.arxiv_2311_17931.completeness_boundedDepth_refutation` (`arXiv:2311.17931v1`; see [Formalization Notes](#formalization-notes)).

Downstream results not formalized (depend on refuted `Lemma 3` and `Lemma 4`): none omitted unverified, since `Theorem 1 (main.tex:356)` is directly disproved above (`Papers.arxiv_2311_17931.completeness_kForces_refutation`, `Papers.arxiv_2311_17931.completeness_boundedDepth_refutation`).

## Module Structure

- [Papers/arxiv_2311_17931.lean](Papers/arxiv_2311_17931/): root export module.
- [Frames.lean](Papers/arxiv_2311_17931/Frames.lean): intuitionistic first-order syntax `IntBoundedFormula` over
  `FirstOrder.Language`, Esenin-Volpin frames `VolpinFrame`, partial term evaluation `evalTerm`,
  forcing `Forces` / `ForcesSentence`, `worldDepth` / `maxDepth` / `KForces`, monotonicity
  (`forces_mono`, `forces_mono_lt`, `kForces_mono_fin`), and branching non-vacuity witness
  `forkVolpinFrame` (`exists_nontrivial_volpinFrame`).
- [SequentAndSoundness.lean](Papers/arxiv_2311_17931/SequentAndSoundness.lean): cut-free G3i sequent calculus `LJDeriv`
  with `depth` and `size`, $k$-consistency (`KConsistent`, `KConsistentSize`, `kConsistent_empty`),
  and standard-axiom disproofs of `Lemma (Soundness)`, Section 3.3 depth accumulation, and
  `Theorem (Completeness)`.
- [CanonicalAndSaturation.lean](Papers/arxiv_2311_17931/CanonicalAndSaturation.lean): `mCF` over Mathlib's `L[[C]]`
  (`FirstOrder.Language.withConstants`), `BiTheory` and `BiTheory.IsReplete`, joint non-vacuity
  `exists_replete_biTheory_nonempty`, canonical structure `canonicalModel`, non-tree proof
  `canonicalRel_not_tree`, and standard-axiom disproofs of `Lemma (Saturation Lemma)` and
  `Lemma (Main Semantic Lemma)`.
- [ArithmeticAndFuzziness.lean](Papers/arxiv_2311_17931/ArithmeticAndFuzziness.lean): Graham arithmetic `grahamLang`
  extending canonical `FirstOrder.Language.arithmetic`, `knuthUpArrow` and `graham64`, soundness of
  `grahamAxioms` in `ℕ` (`grahamAxioms_true_in_nat`), classical inconsistency of `graham64Theory`
  (`graham64Theory_unsatisfiable`), Figure 1 (`figure1VolpinFrame`), chain of inaccessibles
  `inaccTheory`, feasible set theory `FIZF` over `ZFSet` (`isFIZFClosed_hereditarilyFinite`,
  `vonNeumannNat_feasible`, `fizf_inconsistent`, `fig2VolpinFrame`), depth fuzziness `depthFuzzyValue` and
  `minForcingDepth_and` / `minForcingDepth_or`, plus sharp counterexamples
  `imp_depth_counterexample` and `all_depth_counterexample` to Section 5's informal prose formulas.

## Formalization Notes

This document records mathematical statement discrepancies and formalization notes observed while
formalizing Mirco A. Mannucci, *Model Theory of Ultrafinitism II: Deconstructing the Term Model
(First Draft)* (`arXiv:2311.17931v1`, `main.tex`). All disproof
theorems below live in `namespace Papers.arxiv_2311_17931` and rely strictly on standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Refuted Key Results

1. **`Lemma 2 (Soundness)` (`main.tex:212-214`, `arXiv:2311.17931v1`)**
   - **Claimed statement**: If $\phi$ has a cut-free proof of complexity less than $k$, then
     $M \Vdash_k \phi$ in every Esenin-Volpin model $M$ of depth at least $k$.
   - **Discrepancy**: In Esenin-Volpin forcing (`main.tex:147`), $w \models \phi \to \psi$ requires
     every extension $w_1 \ge w$ to check whether some strict predecessor $w_2 < w_1$ forces
     $\phi$. This one-step lag breaks structural contraction / implication distribution even for
     purely implicational intuitionistic tautologies. Specifically, the S-combinator
     `sCombinatorFormula` $= (P_0 \to (P_1 \to P_2)) \to ((P_0 \to P_1) \to (P_0 \to P_2))$ admits a
     cut-free `LJDeriv` derivation (`ljDeriv_sCombinator`) of depth $7$ and size $10$, yet fails
     at every world (and at depth $k$) in the linear chain `soundnessCounterFrame k hk` (depth $k$,
     for all $k \ge 2$) where $P_0$ begins at depth $k - 1$, $P_1$ begins at depth $k$, and $P_2$ is
     unforced.
   - **Formal disproofs**: `Papers.arxiv_2311_17931.soundness_refutation` (ruling out any
     complexity measure `cost : LJDeriv → ℕ`), `Papers.arxiv_2311_17931.soundness_depth_refutation`,
     and `Papers.arxiv_2311_17931.soundness_size_refutation`. The accompanying informal
     depth-accumulation note (`From axioms to theorems: going deeper`, `main.tex:376-393`) fails for
     the same reason (`Papers.arxiv_2311_17931.going_deeper_refutation`).

2. **`Lemma 3 (Saturation Lemma)` (`main.tex:288-290`, `arXiv:2311.17931v1`)**
   - **Claimed statement**: Every small $m$-consistent bi-theory $(S, \Gamma, \Delta)$ extends to a
     small $m$-consistent, $m$-complete, $m$-$\exists$-complete bi-theory $(S_0, \Gamma_0, \Delta_0)$.
   - **Discrepancy**: When $m \ge 5$, for any nonempty finite constant pool $S_0$, an
     implicational chain of length $r = 2^{m+2}$:
     `chainSeedGamma r` $= \{P_0, P_0 \to P_1, \dots, P_{r-1} \to P_r, P_r \to \bot\}$ and
     `chainSeedDelta r` $= \{P_{r+1}\}$ uses only sentences of structural complexity $\le 1 \le m$ and
     empty constants $S = \emptyset \subset S_0$. Every cut-free proof of $\bigwedge \Gamma_0 \to
     \bigvee \Delta_0$ or $\Gamma_0 \vdash \bigvee \Delta_0$ from this seed must apply `impL` to
     every implication in the chain, forcing proof depth $\ge m + 3 > m$ and proof size
     $\ge 2^{m+2} + 2 > m$ (`chain_mConsistent`). Thus the seed bi-theory is $m$-consistent under
     both proof-depth and proof-size bounds. However, any $m$-complete extension $(S', \Gamma',
     \Delta')$ must decide each $P_i$ ($i \le r$) and $\bot$, and repeated modus ponens derivations
     of depth $4$ and size $5$ force $P_0, \dots, P_r, \bot \in \Gamma'$, yielding a depth-$2$ /
     size-$2$ proof of $\bot \to P_{r+1}$ contradicting $m$-consistency.
   - **Formal disproofs**: `Papers.arxiv_2311_17931.saturation_refutation` and
     `Papers.arxiv_2311_17931.saturation_refutation_size`.

3. **`Lemma 4 (Main Semantic Lemma)` (`main.tex:301-303`, `arXiv:2311.17931v1`)**
   - **Claimed statement**: In the canonical model $M_0$, for any closed formula $\phi$,
     $(S, \Gamma, \Delta) \models \phi$ if and only if $\phi \in \Gamma$.
   - **Discrepancy** (for any nonempty finite constant pool $S_0$):
     - For arbitrary closed sentences (unrestricted complexity) at any canonical depth $k \ge 0$,
       every $0$-replete bi-theory $w$ satisfies $w \models \top$ (where $\top := \bot \to \bot$),
       whereas $\top \notin \Gamma$ because $\top$ has structural complexity $1 > 0$.
     - Even when $\phi$ is restricted to bounded-complexity sentences in $\mathrm{m\text{-}CF}$ at
       any canonical depth $k \ge 1$, $1$-consistency does not force deductive closure under
       conjunction elimination (which needs depth $3 > 1$ in `LJDeriv`): the explicit small
       $1$-replete bi-theory $w = (\emptyset, \{Q \land Q\}, \mathrm{1\text{-}CF} \setminus \{Q \land Q\})$
       satisfies $Q \land Q \in \Gamma$ with complexity $1 \le 1$, yet $Q \notin \Gamma$ and no
       predecessor world in $M_0$ forces $Q$, so $w \not\models Q \land Q$.
   - **Formal disproofs**: `Papers.arxiv_2311_17931.mainSemantic_unbounded_refutation` and
     `Papers.arxiv_2311_17931.mainSemantic_bounded_refutation`.

4. **`Theorem 1 (Completeness)` (`main.tex:356-358`, `arXiv:2311.17931v1`)**
   - **Claimed statement**: If $\phi$ is universally true in all Esenin-Volpin models up to depth
     $k$, then $\phi$ is derivable within $k$ steps.
   - **Discrepancy**: The claim fails under both standard readings of "universally true up to depth
     $k$":
     - Under $k$-validity in frames of depth $\ge k$ (`KForces M k φ`), the right-nested chain
       `chainImp P (k + 1)` $= P \to (P \to \dots \to P)$ holds at every world of every Volpin
       frame by monotonicity (`forces_chainImp_succ`), yet any cut-free `LJDeriv` proof requires
       $k + 1$ applications of `impR`, forcing depth and size $\ge k + 2 > k$.
     - Under universal truth in all Volpin frames of maximal depth $\le k$, the negated left-nested
       conjunction `(leftNestedAnd P (k + 1)).neg` holds at every world of every such frame
       (because forcing an $(k+1)$-fold conjunction requires depth $\ge k + 1$), yet is classically
       falsifiable and admits no cut-free `LJDeriv` derivation of any depth or size.
   - **Formal disproofs**: `Papers.arxiv_2311_17931.completeness_kForces_refutation` and
     `Papers.arxiv_2311_17931.completeness_boundedDepth_refutation`.

### 2. Additional Formalization Notes (Minor Source Discrepancies)

- **Volpin frame monotonicity hypotheses and atomic forcing (`main.tex:121-153, 173, 309`)**:
  `VolpinFrame` includes nonempty domains (`dom_nonempty`), domain persistence (`dom_mono`),
  predicate persistence (`rel_mono`), and defined-term persistence (`fun_mono`, `fun_mem_dom`)
  explicitly invoked in the proof of `Monotonicity` (`main.tex:173`), supplies the atomic forcing
  clauses for `equal` and `rel` (`Forces`, `main.tex:173, 309`) omitted from the bullet list at
  `main.tex:141-153`, adopts the strict-successor one-step term-generation reading `w < w'`
  (`main.tex:139`, `VolpinFrame.fun_oneStep`) rather than `w_1 ≥ w` (`main.tex:131`, which would
  collapse all terms into the root domain), and repairs the set-comprehension typo
  `R(w) = {v | w ≤ w}` at `main.tex:136` to `Set.Ici w` (`{v | w ≤ v}`).
- **Canonical accessibility relation (`main.tex:273-280`)**: The canonical relation $R_0$
  (`canonicalRel`) on replete bi-theories does not in general satisfy the rooted-tree predecessor
  linearity condition (`Papers.arxiv_2311_17931.canonicalRel_not_tree`).
- **Graham arithmetic notation and Figure 1 (`main.tex:446-455, 480-483`)**: The prose sentence at
  `main.tex:450` reverses the parameter letters $y, z$ relative to the formal recursion axioms at
  `main.tex:446-448` and $g_1 = 3 \uparrow^3 2$ at `main.tex:454`; the formalization follows the
  three recursion equations (`knuthUpArrow`). In Figure 1 (`main.tex:480, 483`), node $w_8$ omits
  $2^2 = 4$ present in its ancestor $w_5$; `figDom .w8` includes $4$ alongside $0, 1, 65536, g_{64}$
  to preserve domain monotonicity (`dom_mono`).
- **Section 5 composite depth remarks (`main.tex:617-624`)**: While the minimal forcing depth
  formulas for $\land$ and $\lor$ (`minForcingDepth_and`, `minForcingDepth_or`) hold along any path
  when strictly below leaf depth, the informal prose formulas for $\to$ (missing $(d - \cdot)/d$
  normalization and failing as a general depth formula) and $\forall$ (adding $+1$ even at a leaf
  where weak extensions `w ≤ w₁` suffice) fail on concrete linear chains
  (`Papers.arxiv_2311_17931.imp_depth_counterexample`,
  `Papers.arxiv_2311_17931.all_depth_counterexample`).
