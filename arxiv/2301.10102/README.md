# Improved Pseudorandom Generators for $\mathsf{AC}^0$ Circuits

Lean 4 (`v4.36.0`) formalization of Xin Lyu's paper *Improved Pseudorandom Generators for $\mathsf{AC}^0$ Circuits* (`arXiv:2301.10102`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axioms.

## Source & Attribution

- **Title**: *Improved Pseudorandom Generators for $\mathsf{AC}^0$ Circuits*
- **Author(s)**: Xin Lyu
- **Copyright**: Copyright © 2023 Xin Lyu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2301.10102 (`arXiv:2301.10102`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Overview

All definitions, lemmas, algorithms, and theorems of `arXiv:2301.10102` are formalized inside `namespace Papers.arxiv_2301_10102` on top of canonical `Mathlib`, `Cslib`, and `CslibFrontier` carriers (including `Cslib.BitString`, `Cslib.BitString.PartialAssignment`, `Cslib.BitString.Fools`, `Cslib.BitString.IsSmallBias`, `Cslib.BitString.fourierCoeff`, `Cslib.Logic.PL.{Literal,Term,DNF,CNF}`, `Cslib.DecisionTree`, `Cslib.Probability.IsKWiseIndependentHash`, `Cslib.Circuits.Boolean.AltFormula`, and `Cslib.Circuits.Circuit Cslib.Circuits.Boolean.Unbounded.signature`):

1. **Derandomized Switching and Multi-Switching Lemmas (Sections 2, 5, 6):**
   - Full canonical decision tree construction (`dnfCDT`), single-switching witness searcher and CNF witness tester (`SingleSwitchingWitness.lean`, `SingleSwitchingTester.lean`), and the fully derandomized single-switching lemma (`lyu_derandomized_switching_lemma`, `SingleSwitching.lean`).
   - Powerful refutations (`exists_powerful_refutation`, `MultiSwitchingRefutation.lean`), global prewitness and completion counting (`MultiSwitchingCounting.lean`), and the fully derandomized multi-switching lemma (`lyu_derandomized_multi_switching_lemma`, `lyu_multi_switching_lemma_independent`, `MultiSwitching.lean`).
2. **Partitioning-Based $\mathsf{AC}^0$ PRG (Section 4 — Theorems 1 and 3):**
   - Given any valid `CNFPRGProvider` (abstracting the cited CNF PRG of De–Etesami–Trevisan–Tulsiani and Tal, Theorem 2 in `mybib.tex:502-504`), `lyuAC0PRG` / `lyuAltAC0PRG` / `lyuDagAC0PRG` fool depth-$d$ size-$m$ $\mathsf{AC}^0$ formulas, canonical `Cslib.Circuits.Boolean.AltFormula n d`, and general unbounded-fan-in DAG circuits `Cslib.Circuits.Circuit Unbounded.signature n 1` to error $1/\varepsilon^{-1}$ with seed length $O_d(\log^{d-1} m \cdot \log(m/\varepsilon) \cdot \log\log m)$ (`lyuAC0PRG_spec`, `lyuAC0PRG_seed_bound`, `lyuAltAC0PRG_fools`, `lyuAltAC0PRG_seed_bound`, `lyuDagAC0PRG_fools`, `lyuDagAC0PRG_seed_bound`).
   - For circuits with bounded bottom fan-in $k$, `lyuFaninAC0PRG` and the adaptive `lyuAltFaninPRG` achieve seed length $O_d((\log^2 m + k \cdot \log^{d-2} m) \cdot \log(m/\varepsilon) \cdot \log\log m)$ for every $d \ge 2$ and arbitrary $k \in \mathbb{N}$ (`lyuAltFaninPRG_fools`, `lyuAltFaninPRG_seed_bound`).
   - Formalization of the Section 4 final remark (`mybib.tex:622`): shaving $\log\log m$ in the base CNF PRG shaves $\log\log m$ across all depths $d \ge 2$ (`lyuAC0PRG_seed_bound_noLogLog`).
3. **Self-Contained Unconditional Instantiation (Standard Lean Axioms):**
   - Without invoking any external CNF-PRG axiom, `Depth2CriticalityHelpers.lean`, `FourierCriticality.lean`, `PolarizedWalk.lean`, and `PolarizedCNFPRG.lean` establish depth-2 half-point criticality directly from the derandomized switching lemmas (`ac0_depth2_isHereditarilyCriticalAtHalf`) and build an unconditional polarized-walk `CNFPRGProvider` (`uncondPolarizedCNFPRG`, `uncondPolarizedCNFPRG_isValid`) of seed length $O(\log^2 m \cdot \log^2(m/\varepsilon))$ (`uncondPolarizedCNFPRG_seed_bound`).
   - Instantiating the partitioning PRG with `uncondPolarizedCNFPRG` yields completely unconditional polylogarithmic-seed $\mathsf{AC}^0$ PRGs (`lyuUncondAC0PRG`, `lyuUncondDagAC0PRG`) of seed length $O_d(\log^{d+1} m \cdot \log^2(m/\varepsilon))$ under standard Lean axioms (`lyuUncondAC0PRG_spec`, `lyuUncondAC0PRG_seed_bound`, `lyuUncondDagAC0PRG_fools`, `lyuUncondDagAC0PRG_seed_bound`).

## Source-to-Lean Correspondence

| Paper Item (`mybib.tex`) | Lean Declaration(s) | Module |
| :--- | :--- | :--- |
| Theorem 1 (`theo:prg-ac0`, L146, L497) | `lyuAC0PRG`, `lyuAC0PRG_spec`, `lyuAC0PRG_seed_bound`; `lyuAltAC0PRG*`, `lyuDagAC0PRG*` | `PartitioningPRG`, `SeedBounds`, `CircuitBridge` |
| Section 2.1 Ajtai–Wigderson template (L167–254) | `ajtaiWigdersonRestr`, `ajtaiWigdersonIterPRG`, `ajtaiWigdersonIterPRG_fools` | `LayeredFormula` |
| Lemma 1 / Intro Single Switching (`lemma:intro-single`, L264) | `lyu_derandomized_switching_lemma` | `SingleSwitching` |
| Lemma 2 / Intro Multi-Switching (`lemma:intro-multi`, L285) | `lyu_multi_switching_lemma_independent`, `lyu_derandomized_multi_switching_lemma` | `MultiSwitching` |
| Definition 1 (`def:partial-dt`, L463) | `HasPartialDT`, `hasPartialDT_map_restrictDNF_iff` | `CanonicalDT` |
| Definition 2 ($k$-wise independent hash, L471) | `IsKWiseIndependent`, `isKWiseIndependent_of_cslib` | `Defs` |
| Lemma 3 (Explicit $k$-wise hash, L482) | `rsKWiseBitStringHash`, `rsKWiseBitStringHash_isKWiseIndependentHash`, `rsKWiseHash`, `rsKWiseHash_isKWiseIndependent`, `rsHashBucket_isKWisePBounded` | `Primitives` |
| Definition 3 ($k$-wise $p$-bounded subset, L488) | `IsKWisePBounded`, `kelleySmallBiasSubset_isKWisePBounded`, `dyadicSubset_isKWisePBounded` | `Defs`, `Primitives`, `Depth2CriticalityHelpers` |
| Theorem 2 (Base CNF PRG, `theo:prg-cnf`, L502) | `CNFPRGProvider` (abstract interface); `uncondPolarizedCNFPRG`, `uncondPolarizedCNFPRG_isValid`, `uncondPolarizedCNFPRG_seed_bound` (unconditional instantiation) | `Defs`, `PolarizedCNFPRG`, `UncondSeedBounds` |
| Lemma 4 (`lemma:multi-switching`, L510) | `lyu_derandomized_multi_switching_lemma` | `MultiSwitching` |
| Theorem 3 (`theo:prg-ac0-fanin`, L525) | `lyuFaninAC0PRG`, `lyuFaninAC0PRG_spec`, `lyuFaninAC0PRG_seed_bound`; `lyuAltFaninPRG`, `lyuAltFaninPRG_fools`, `lyuAltFaninPRG_seed_bound` | `PartitioningPRG`, `SeedBounds`, `CircuitBridge` |
| Section 4 Partitioning Generator (eq. `eq:prg-def`, L545) | `partitioningCombine`, `partitioningCombine_eq_bucket_xor`, `partitioningStepPRG`, `layeredPRG`, `layeredPRG_fools` | `PartitioningPRG` |
| Section 4 Final Remark (shaving $\log\log m$, L622) | `layeredPRGSeedLen_noLogLog_bound`, `lyuAC0PRG_seed_bound_noLogLog` | `UncondSeedBounds` |
| Lemma 5 (`lemma:single-switching`, L633) | `lyu_derandomized_switching_lemma`, `lyu_derandomized_switching_lemma_ge` | `SingleSwitching` |
| Section 5.1 Canonical Decision Tree (L651) | `dnfCDT`, `dnfCDT_eval_eq`, `normDNF`, `eval_normDNF` | `CanonicalDT` |
| Definitions 4–5 & Remark 1 (`def:witness`, `def:partial-witness`, `remark:unique-completion`, L685–715) | `runDNFWitnessAux`, `runDNFWitnessAux_unique_js`, `validCompleteWitnesses`, `witnessTesterCNF` | `SingleSwitchingWitness`, `SingleSwitchingTester` |
| Lemma 6 (`lemma:find-witness`, L751) | `witnessSearcher`, `witnessSearcher_uniform_prob_eq` | `SingleSwitchingWitness`, `SingleSwitchingTester` |
| Definition 6 & Lemma 7 (`def:powerful-refutation`, `lemma:exists-powerful-refutation`, L916–924) | `runGlobalWitnessAux`, `exists_powerful_refutation` | `MultiSwitchingRefutation` |
| Definitions 7–8, Corollary 1, Remark 2 (`remark:multi-unique-completion`, L941–983) | `GlobalPrewitnessPool`, `validGlobalCompleteWitnesses`, `runGlobalWitnessAux_unique`, `card_validGlobalCompleteWitnesses_le`, `globalWitnessTesterCNF` | `MultiSwitchingRefutation`, `MultiSwitchingCounting` |
| Lemma 8 (`lemma:find-global-witness`, L1020) | `globalWitnessSearcher`, `globalWitnessSearcher_uniform_prob_eq` | `MultiSwitchingCounting` |
| Joint intended-domain non-vacuity witness | `headline_nonvacuity_witness` | `CircuitBridge` |

## Module Structure

- `Papers/arxiv_2301_10102.lean` — root umbrella exporting all submodules.
- `Papers/arxiv_2301_10102/Defs.lean` — core Boolean/PRG/circuit/Fourier/restriction definitions and bridges to `Cslib`.
- `Papers/arxiv_2301_10102/CanonicalDT.lean` — `dnfCDT`, `normDNF`, `dtLeaves`, `dtNeg`, and `HasPartialDT`.
- `Papers/arxiv_2301_10102/Primitives.lean` — small-bias generators, Reed–Solomon $k$-wise independent hash families, and Kelley's $s$-wise $p$-bounded subset sampler.
- `Papers/arxiv_2301_10102/SingleSwitchingWitness.lean`, `SingleSwitchingTester.lean`, `SingleSwitching.lean` — witness searcher, CNF tester, and fully derandomized single-switching lemma.
- `Papers/arxiv_2301_10102/MultiSwitchingRefutation.lean`, `MultiSwitchingCounting.lean`, `MultiSwitching.lean` — powerful refutations, global witness counting/searching, and fully derandomized multi-switching lemma.
- `Papers/arxiv_2301_10102/Depth2CriticalityHelpers.lean`, `FourierCriticality.lean`, `PolarizedWalk.lean`, `PolarizedCNFPRG.lean` — self-contained unconditional depth-2 half-point criticality and polarized-walk CNF PRG.
- `Papers/arxiv_2301_10102/LayeredFormula.lean`, `LayeredOps.lean`, `PartitioningPRG.lean` — Ajtai–Wigderson template, layered alternating formulas, and partitioning PRG construction and hybrid proof.
- `Papers/arxiv_2301_10102/SeedBounds.lean`, `UncondSeedBounds.lean` — explicit non-asymptotic seed-length theorems for Theorems 1 and 3, the $\log\log m$-shaving remark, and the unconditional polarized-walk instantiation.
- `Papers/arxiv_2301_10102/CircuitBridge.lean` — bridges to canonical `Cslib.Circuits.Boolean.AltFormula` and general unbounded-fan-in DAG `Cslib.Circuits.Circuit Unbounded.signature n 1`, plus non-degenerate intended-domain joint non-vacuity witnesses.

## Formalization Notes

- **Multi-switching ceiling and error-term factor (`mybib.tex:518`):** In `lyu_derandomized_multi_switching_lemma`, the integer exponent of $m$ is written explicitly as `ceilDiv t w` ($\lceil t / w \rceil$), and the pseudorandom error term carries the explicit global-witness count bound `m ^ ceilDiv t w * (24 * m) ^ (t + k) * eps` (accounting for the at most $m^{\lceil t / w \rceil}$ choices of failing DNF index across rounds). In the partitioning PRG (`mkLayeredStepParams`), `epsInvX` absorbs this `m ^ rMax` factor directly, so the asymptotic seed-length bounds of Theorems 1 and 3 are unaffected.
- **External CNF PRG (Theorem 2, `mybib.tex:502-504`):** Rather than axiomatizing the cited external CNF PRG of De–Etesami–Trevisan–Tulsiani (2010) and Tal (2017), the main partitioning-PRG theorems (`lyuAC0PRG`, `lyuAltAC0PRG`, `lyuDagAC0PRG`, `lyuAltFaninPRG`) take any valid `base : CNFPRGProvider` and transfer its seed bound with exact constants. In addition, `uncondPolarizedCNFPRG` provides a completely self-contained, unconditionally verified `CNFPRGProvider` under standard Lean axioms via depth-2 half-point criticality and polarized random walks.
- **Arbitrary bottom fan-in $k$ in Theorem 3 (`mybib.tex:525-527`, `L583`):** The proof in `mybib.tex:583` uses $k \le \log m$ in the switching error term. To make Theorem 3 hold for every $k \in \mathbb{N}$ without an upper bound on $k$, `lyuAltFaninPRG` uses `0` bits when $k = 0$ (constant functions), `lyuFaninAC0PRG` when $1 \le k \le \lceil\log_2(m+2)\rceil$, and falls back to the unbounded-fan-in generator `lyuAltAC0PRG` when $k > \lceil\log_2(m+2)\rceil$, establishing the stated $O_d((\log^2 m + k \cdot \log^{d-2} m) \cdot \log(m/\varepsilon) \cdot \log\log m)$ bound uniformly over all $k \in \mathbb{N}$.
- **Circuit carrier for Theorem 3 (`mybib.tex:525-527`):** Unlike Theorem 1—which provides bridges to both canonical `Cslib.Circuits.Boolean.AltFormula` (`lyuAltAC0PRG`) and general unbounded-fan-in DAG circuits `Cslib.Circuits.Circuit Unbounded.signature n 1` (`lyuDagAC0PRG`, `lyuUncondDagAC0PRG`)—Theorem 3 is formalized over canonical `Cslib.Circuits.Boolean.AltFormula` (`lyuAltFaninPRG`) and `LayeredFormula` (`lyuFaninAC0PRG`) rather than general DAG `Circuit` (constant-depth DAG-to-formula unfolding is polynomially equivalent for fixed depth $d$).
