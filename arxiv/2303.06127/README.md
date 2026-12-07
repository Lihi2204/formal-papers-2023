# Any-Order Online Interval Selection (`arXiv:2303.06127v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Any-Order Online Interval Selection*
- **Author(s)**: Allan Borodin, Christodoulos Karavasilis
- **Copyright**: Copyright © 2023 Allan Borodin, Christodoulos Karavasilis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2303.06127 (`arXiv:2303.06127v3`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes all definitions, algorithms, lemmas, propositions, observations, and
theorems of *Any-Order Online Interval Selection* (`arXiv:2303.06127v3`) in Lean 4 under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom or
literature axioms.

## Module Structure

| Module | Contents |
| --- | --- |
| `Papers.arxiv_2303_06127.Defs` | Half-open intervals, conflict/subsumption relations, `optSize`, distinct lengths, nesting depth, `DetAlg`, `IrrevocableDetAlg`, `DetMemAlg` |
| `Papers.arxiv_2303_06127.RandDefs` | `MemRandAlg`, `BehavioralRandAlg`, `RandAlg`, `WeightedInterval`, `optWeight`, `expectedWeight`, `permuteList` |
| `Papers.arxiv_2303_06127.AlgSub` | Lemma 3.1, Algorithm 1 (`algSub`), charging analysis (`prop_direct`, `prop_transfer`), Theorem 3.2, tight `k = 2` witness |
| `Papers.arxiv_2303_06127.DetLowerBound` | Shared nested 4-interval chain gadget, Theorem 3.5, disjoint-copy repetition |
| `Papers.arxiv_2303_06127.RandLowerBounds` | Memoryless randomized `2k` lower bounds (w.h.p. and expected, Theorem 3.6), randomized `4/3` lower bound (behavioral and mixed, Lemma 3.7) |
| `Papers.arxiv_2303_06127.CallControl` | Call control on the line, rational-endpoint grid embedding, Garay et al. (1997) `algGaray`, Observations 3.8 and 3.9 |
| `Papers.arxiv_2303_06127.ArbitraryWeights` | Unconditional any-order proof of Fung et al. (2014, Thm 3.1), Algorithm `ARB` (Theorem 4.1), unknown-length reservoir variant, `k`-only unweighted non-revoking `2k` algorithm (`greedyOnLengthIndex`, `classifyGreedyAlg`) |
| `Papers.arxiv_2303_06127.RandomOrderBase` | Random-order model, fiber-uniform permutation bounds on `romBadInst`, Lemmas 5.1 and 5.2 |
| `Papers.arxiv_2303_06127.RandomOrder` | Section 5.1, Lemmas 5.3–5.4, 2-conflict replacement, Theorem 5.5, endpoint-dependent local dichotomy and bounds, outward-diverging 3-interval analysis, non-vacuity witnesses |

## Main Results

All declarations live in `namespace Papers.arxiv_2303_06127`.

| Source Item (`main.tex`) | Lean Declaration(s) |
| --- | --- |
| Section 2–3.1: Models & Algorithm 1 (`main.tex:93-114, 195-213`) | `HalfOpenInterval`, `optSize`, `numDistinctLengths`, `nestingDepth`, `DetAlg`, `IrrevocableDetAlg`, `DetMemAlg`, `algSub` |
| Lemma 3.1 (`main.tex:215-221`) | `lemma_need_rev_ratio`, `lemma_need_rev` |
| Proposition 3.3 (`main.tex:276-281`) | `prop_direct` |
| Proposition 3.4 (`main.tex:282-287`) | `prop_transfer_nestingDepth`, `prop_transfer` |
| Theorem 3.2 & `2(d+1)` sharpening (`main.tex:105, 262-290`) | `theorem_pos_2d_plus_1`, `theorem_pos_2k`, `algSub_isCompetitive` |
| Figure 4 tight `k = 2` instance (`main.tex:289-330`) | `fig4TightInst`, `algSub_tight_k2` |
| Theorem 3.5 & repetition (`main.tex:113, 332-377`) | `theorem_neg_2k`, `not_det_competitive_lt_2k`, `theorem_neg_2k_repeated` |
| Definition 3.1 (`main.tex:380-384`) | `MemRandAlg` |
| Theorem 3.6: Memoryless randomized `2k` lower bound (`main.tex:385-391`) | `theorem_memRand_neg_2k_whp`, `theorem_memRand_neg_2k_expected` |
| Lemma 3.7: Randomized `4/3` lower bound (`main.tex:428-434`) | `lemma_rand_lower_bound_four_thirds`, `lemma_rand_lower_bound_four_thirds_pmf` |
| Section 3.2: Call Control & Garay et al. (`main.tex:437-444`) | `CallControlRequest`, `CallControlRequest.toInterval_conflicts_iff`, `exists_rational_callControl_embedding`, `algGaray` |
| Observation 3.8 (`main.tex:446-557`, Figures 7–8) | `observation_garay_2k_minus_2` |
| Observation 3.9 (`main.tex:558-607`, Figure 9) | `observation_sub_2k_garay_1` |
| Section 4: Fung et al. (2014, Thm 3.1) any-order (`main.tex:611-612`) | `fungParityRun`, `fungAlg`, `fung_two_competitive` |
| Theorem 4.1: Algorithm `ARB` (`main.tex:614-621`) | `arbAlg`, `theorem_arb_2k_competitive` |
| Section 4: Unknown-length reservoir & unweighted no-revoke (`main.tex:622`) | `arbReservoirAlg`, `arbReservoirAlg_eq_arbAlg`, `theorem_arb_reservoir_2k_competitive`, `greedyOnLengthIndex`, `classifyGreedyAlg`, `theorem_unweighted_no_revoke_2k` |
| Lemma 5.1: Always-replace (`main.tex:681-686`) | `IsAlwaysReplace`, `lemma_always_replace_cr_2` |
| Lemma 5.2: Never-replace (`main.tex:688-693`) | `IsNeverReplace`, `lemma_never_replace_cr_2` |
| Section 5.1: Overlaps `≤ L/2` (`main.tex:695-698`) | `IsOverlapBased`, `section5_1_small_overlap_one_directional` |
| Lemma 5.3: `F_l(γ) = 0` (`main.tex:703-708`) | `lemma_large_overlap_fl_zero` |
| Lemma 5.4: `F_r(γ) = 1` (`main.tex:709-714`) | `lemma_large_overlap_fr_one` |
| Section 5: 2-conflict replacement (`main.tex:761-762`) | `RejectsTwoConflicts`, `lemma_two_conflict_forces_cr_2` |
| Theorem 5.5: One-directional necessity (`main.tex:764-766`) | `IsOneDirectional`, `theorem_random_order_one_directional` |
| Section 5 endpoint-dependent discussion (`main.tex:629`) | `lemma_endpoint_dependent_local_cr_2`, `theorem_endpoint_dependent_local_dichotomy`, `outwardAlg`, `outwardAlg_three_interval_bound` |

## Upstream Dependencies

In addition to `Mathlib`, this formalization builds directly on:

- `Cslib.Probability.PMF` (`uniformOfFintype`, `uniformOfFinset`)
- `CslibFrontier.Probability.PMF.Expect` (`tsum_map_mul`, `tsum_bind_mul`)
- `CslibFrontier.Probability.PMF.ToReal` (`toReal_apply_le_one`)

## Formalization Notes

- **Algorithm 1**: The pseudocode (`main.tex:201-210`) omits an explicit branch for
  when an incoming interval conflicts with no currently accepted interval, while the prose
  (`main.tex:195`) specifies accepting it. `algSub` implements the complete rule from the prose.
- **Observation 3.9 (`main.tex:558-607`, Figure 9)**: The construction places `k` nested
  intervals `L_1 ⊃ ⋯ ⊃ L_k` together with `2k` unit-length conflicting intervals `R_1, …, R_{2k}`
  (using `k + 1` distinct lengths in total, so `algSub` keeps `1` interval while `algGaray` keeps
  all `2k` optimal intervals).
- **Unconditional Fung et al. (2014) and unweighted no-revoke algorithm**: Rather than axiomatizing
  Theorem 3.1 of Fung et al. (2014), `ArbitraryWeights.lean` proves `fung_two_competitive` directly
  via integer grid-point parity partitioning under standard Lean axioms, establishing any-order
  `2`-competitiveness for single-length arbitrary-weight instances. For the unweighted non-revoking
  remark (`main.tex:622`), `classifyGreedyAlg` and `theorem_unweighted_no_revoke_2k` use
  `greedyOnLengthIndex` to pick an arrival-order length index `j ∈ {0, …, k - 1}` uniformly at
  random, requiring only the bound `k` on distinct lengths without prior knowledge of the set of
  lengths.
- **Memoryless randomized `2k` lower bound (`main.tex:385-391`)**: We prove both the
  high-probability bound for every `p < 1` (`theorem_memRand_neg_2k_whp`, forcing `Pr[|ALG| ≤ 1] ≥ p`
  with `OPT ≥ 2k`) and the expected competitive ratio lower bound for every `c < 2k`
  (`theorem_memRand_neg_2k_expected`).
- **Section 5 random-order model (`main.tex:628-629, 679, 709-714, 764-766`)**:
  `IsAlwaysReplace` formalizes replacement whenever a conflict occurs (`main.tex:679`), and
  `lemma_large_overlap_fr_one` reduces `F_l(γ) = 0` directly to `lemma_large_overlap_fl_zero`
  (`main.tex:709-714`). Theorem 5.5 is formalized in the overlap-determined `(F_l, F_r)` model
  (`IsOverlapBased`, `theorem_random_order_one_directional`), handling empty-set rejection cleanly
  via `rom_reject_empty_cr_2`. For arbitrary endpoint-dependent `DetMemAlg`,
  `lemma_two_conflict_forces_cr_2`, `lemma_endpoint_dependent_local_cr_2`, and
  `theorem_endpoint_dependent_local_dichotomy` establish the placement-invariant local lower
  bounds at every interval, while `outwardAlg_three_interval_bound` proves that the
  outward-diverging endpoint-dependent algorithm `outwardAlg` achieves expected size `≥ 3/2` on
  every 3-interval gadget `romBadInst I₁ I₂ I₃ M` (`main.tex:629`).

