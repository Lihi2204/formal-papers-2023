# Invertible Bloom Lookup Tables with Less Memory and Randomness

Lean 4 (`v4.36.0`) formalization of *"Invertible Bloom Lookup Tables with Less Memory and
Randomness"* by Nils Fleischhacker, Kasper Green Larsen, Maciej Obremski, and Mark Simkin
(`arXiv:2306.07583`, DOI `10.4230/LIPIcs.ESA.2024.54`).

All constructions, lemmas, theorems, counterexamples, and non-vacuity witnesses are formalized
completely with zero `sorry`s and verified strictly under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with no megatheorem axioms.

## Source & Attribution

- **Title**: *Invertible Bloom Lookup Tables with Less Memory and Randomness*
- **Author(s)**: Nils Fleischhacker, Kasper Green Larsen, Maciej Obremski, Mark Simkin
- **Copyright**: Copyright © 2023 Nils Fleischhacker, Kasper Green Larsen, Maciej Obremski, Mark Simkin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2306.07583 (`arXiv:2306.07583`); DOI: https://doi.org/10.4230/LIPIcs.ESA.2024.54
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live in `namespace Papers.arxiv_2306_07583` and are exported through the root
module `Papers/arxiv_2306_07583.lean`:

- `Papers/arxiv_2306_07583/BasicIBLT.lean`: Basic and Stacked IBLT structures and operations
  (`BasicIBLT`, `basicInit`, `basicInsert`, `basicDelete`, `basicListEntries`, `StackedConfig`,
  `StackedIBLT`, `stackedInit`, `stackedInsert`, `stackedDelete`, `stackedListEntries`, `remSet`,
  `stackedListEntries_eq_iff`), formalizing Figures 1–2.
- `Papers/arxiv_2306_07583/PathGraph.lean`: Path-forest graph structure (`OrderedPair`,
  `StrictPair`, `pairGraph`, `strictPairGraph`, `IsPathForest`, `pathForests`, `pathListSet`,
  `strictPathListSet`) and exact path-forest counting (`card_pathForests_mul_le`).
- `Papers/arxiv_2306_07583/PathGraphCount.lean`: Counting bounds for path-forest pair lists
  (`card_strictPathListSet_le`, `lemma_count_counterexample`, `card_pathListSet_le`), formalizing
  Lemma 3 (`lem:count`).
- `Papers/arxiv_2306_07583/UniqueHashing.lean`: Limited-independence unique hashing
  (`collidingCount`, `dens_colliding_gt_half_le_of_pairwise`, `uniqueHashing_tail_bound`,
  `uniqueHashing_of_kWiseIndependent`), formalizing Section 3 and Theorem 2 (`thm:limitind`).
- `Papers/arxiv_2306_07583/StackedIBLT.lean`: Stacked IBLT schedule, space bound, independence
  bound, and decoding probability (`stackedConfig`, `stackedIndependence`,
  `stackedConfig_totalCells_le`, `stackedIndependence_le`, `remSet_empty_prob_ge`,
  `stackedIBLT_main`), formalizing Section 4.1 and Theorem 1 (`thm:mainiblt`).
- `Papers/arxiv_2306_07583/ExpHash.lean`: Exponential hash function `g_a(x) = a ^ x mod q`
  (`expHash`, `lemma_helpful_counterexample_single`, `lemma_helpful_counterexample_repeated`,
  `prob_expHash_sum_eq_le`), formalizing Section 4.2 Lemma 4 (`lem:helpful`).
- `Papers/arxiv_2306_07583/SubtractionIBLT.lean`: Subtraction-capable Basic and Stacked IBLTs
  (`SubBasicIBLT`, `subBasicInit`, `subBasicInsert`, `subBasicDelete`, `subBasicSub`,
  `subBasicListEntries`, `SubStackedIBLT`, `subStackedInit`, `subStackedInsert`,
  `subStackedDelete`, `subStackedSub`, `subStackedListEntries`, `subStackedIBLT_main`),
  formalizing Section 4.2, Figures 3–4, and Theorem 5.
- `Papers/arxiv_2306_07583/LowerBound.lean`: Space lower bound for classic peeling IBLTs
  (`ClassicCellSubset`, `ClassicIBLTHash`, `classicPeel`, `ClassicPeelSucceeds`,
  `classicIBLT_kn_lt_cm_log_m`, `inv_choose_gt_rpow`, `classicIBLT_space_lower_bound`),
  formalizing Section 4.3 (`sec:lower`).
- `Papers/arxiv_2306_07583/Witnesses.lean`: Concrete joint non-vacuity witnesses on
  intended-domain objects for every headline theorem (`witness_repaired_lemma_count`,
  `witness_uniqueHashing`, `witness_stackedIBLT_main`, `witness_repaired_lemma_helpful`,
  `witness_subStackedIBLT_main`, `witness_classicIBLT_space_lower_bound`).

## Paper-to-Lean Correspondence

| Paper Result (`main.tex`, `arXiv:2306.07583`) | Lean Declaration(s) | Status |
| :--- | :--- | :--- |
| Figures 1–2 (`fig:stackedfilter`, `fig:basicfilter`, lines 337–413) | `BasicIBLT`, `StackedIBLT`, `basic*`, `stacked*`, `stackedListEntries_eq_iff` | Faithful |
| Theorem 1 (`thm:mainiblt`, lines 158–160, 425–460) | `stackedIBLT_main`, `stackedConfig_totalCells_le`, `stackedIndependence_le`, `remSet_empty_prob_ge` | Faithful |
| Theorem 2 (`thm:limitind`, lines 164–170, 228–298) | `uniqueHashing_of_kWiseIndependent`, `uniqueHashing_tail_bound` | Faithful |
| Lemma 3 (`lem:count`, lines 272–278, 300–316) | `card_pathListSet_le`, `card_strictPathListSet_le`, `lemma_count_counterexample` | Repaired (see Formalization Notes) |
| Figures 3–4 (`fig:stackedfilterwithsubstraction`, `fig:basicfilterwithsubtract`, lines 476–511, 538–588) | `SubBasicIBLT`, `SubStackedIBLT`, `subBasic*`, `subStacked*` | Faithful |
| Lemma 4 (`lem:helpful`, lines 513–519, 521–536) | `prob_expHash_sum_eq_le`, `lemma_helpful_counterexample_single`, `lemma_helpful_counterexample_repeated` | Repaired (see Formalization Notes) |
| Theorem 5 (lines 590–643) | `subStackedIBLT_main` | Faithful |
| Section 4.3 Lower Bound (`sec:lower`, lines 646–680) | `classicIBLT_kn_lt_cm_log_m`, `inv_choose_gt_rpow`, `classicIBLT_space_lower_bound` | Faithful |

## Formalization Notes

During formalization of `arXiv:2306.07583`, two intermediate lemmas were found to require minor
refinements relative to their literal printed statements in `main.tex`.
Both downstream main theorems (Theorem 2 and Theorem 5) remain completely valid as stated.

1. **Lemma 3 (`lem:count`, `main.tex:272-278, 300-316`, `arXiv:2306.07583`)**:
   - *Observation*: In the proof of Lemma 3, each undirected edge `{u, v}` of a path forest
     corresponds to two ordered pairs `(u, v)` and `(v, u)`, contributing a factor of
     `2 ^ (q - c)` for the first appearances of the `q - c` edges and `2 ^ (r - (q - c))` for the
     remaining `r - (q - c)` list positions—a combined factor of `2 ^ r`. In the algebraic
     transition from `main.tex:314` to `main.tex:315`, this `2 ^ r` factor is dropped, causing the
     literal upper bound `(4 * e * r / q) ^ (q - c) * q ^ r * n ^ q * q ^ (-c)` to fail for
     ordered-pair lists `pathListSet n r q c` (for example at `n = 3, r = 50, q = 3, c = 1`, where
     `q ≤ 2 * r` and `c ≤ q / 2` hold).
   - *Counterexample*: `Papers.arxiv_2306_07583.lemma_count_counterexample` proves under standard
     Lean axioms that `(4 * e * 50 / 3) ^ 2 * 3 ^ 50 * 3 ^ 3 * 3 ^ (-1) < |(pathListSet 3 50 3 1)|`.
   - *Repair & Downstream Impact*: `Papers.arxiv_2306_07583.card_pathListSet_le` proves the
     repaired upper bound with the restored `2 ^ r` factor for ordered-pair lists. Moreover,
     restricting to canonically oriented pairs `i < j` (`strictPathListSet n r q c`) removes the
     `2 ^ r` orientation factor directly (`Papers.arxiv_2306_07583.card_strictPathListSet_le`),
     and Theorem 2 (`Papers.arxiv_2306_07583.uniqueHashing_of_kWiseIndependent`) holds unmodified
     with the exact constants stated in the paper.

2. **Lemma 4 (`lem:helpful`, `main.tex:513-519`, `arXiv:2306.07583`)**:
   - *Observation*: The literal statement of Lemma 4 quantifies over arbitrary keys
     `k_1, ..., k_ℓ ∈ Z_p` and arbitrary signs `σ_1, ..., σ_ℓ ∈ {+1, -1}` without requiring the
     keys to be pairwise distinct or excluding the trivial single positive-key case
     `ℓ = 1, σ_1 = 1`. In both omitted edge cases, the polynomial
     `X ^ (∑ σ_i k_i) - ∑ σ_i X ^ (k_i)` vanishes identically, so the collision identity holds for
     every `a ∈ (ZMod q)ˣ` (probability `1 > (2 * ℓ * p + 1) / q`).
   - *Counterexamples*: `Papers.arxiv_2306_07583.lemma_helpful_counterexample_single`
     (`p = 2, q = 7, ℓ = 1, k = ![0], σ = ![1]`) and
     `Papers.arxiv_2306_07583.lemma_helpful_counterexample_repeated`
     (`p = 2, q = 17, ℓ = 3, k = ![0, 0, 1], σ = ![1, -1, 1]`) verify both edge cases under
     standard Lean axioms.
   - *Repair & Downstream Impact*: `Papers.arxiv_2306_07583.prob_expHash_sum_eq_le` proves
     Lemma 4 under the explicit hypotheses `Function.Injective k` and
     `ℓ ≠ 1 ∨ ∃ i, σ i ≠ 1`. In Section 4.2, Theorem 5 (`Papers.arxiv_2306_07583.subStackedIBLT_main`)
     only invokes Lemma 4 on cells holding `ℓ ≥ 2` distinct keys from `S △ S'`, so Theorem 5 holds
     unmodified.

## Upstream Libraries Reused

- `Cslib.Probability.IsKWiseIndependentHash` and `isKWiseIndependentHash_id`
  (`CslibFrontier.Probability.KWiseIndependent`)
- `Cslib.Probability.PMF` (`uniformOfFintype`, `pi`, `pi_uniformOfFintype`,
  `pi_sum_le_one_sub_mul` from `CslibFrontier.Probability.Chernoff`, and event/union lemmas from
  `CslibFrontier.Probability.PMF.{Event,Union}`)
- `CslibFrontier.Foundations.Data.Finset.Expect` (`Fintype.expect_boole`,
  `Fintype.mul_dens_filter_le_expect`, `Fintype.expect_prod_type`, `Fintype.expect_equiv`)
- `CslibFrontier.Foundations.Data.Nat.Choose.Real` (`Nat.choose_le_exp_mul_div_pow`)
- `Mathlib` simple graphs & acyclicity (`Mathlib.Combinatorics.SimpleGraph.Acyclic`), polynomial
  root bounds (`Mathlib.Algebra.Polynomial.Roots`), finite fields
  (`Mathlib.FieldTheory.Finite.Basic`), and finitely supported functions
  (`Mathlib.Data.Finsupp.Single`).
