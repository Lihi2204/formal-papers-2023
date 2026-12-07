# Uniformly Random Colourings of Sparse Graphs (`arXiv:2303.15367v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source paper: Eoin Hurley and François Pirot, *Uniformly Random Colourings of Sparse Graphs*,
`arXiv:2303.15367v1` (`HuPi23.tex`).

All four formalization notes below are minor, repairable mathematical discrepancies in the compiled source of
`arXiv:2303.15367v1`. Each is paired with a machine-checked counterexample in
`Papers/arxiv_2303_15367/Errata.lean` and a sharp amended theorem used to carry every downstream
theorem of the paper under standard Lean axioms.

---

### 1. Constant `6μ` vs `e^{-σ}` in the Product-Moment Chernoff Tail (Theorem 3.3)

- **Compiled location**: Theorem 3.3 (`HuPi23.tex:669-671`, `arXiv:2303.15367v1`).
- **Issue**: For binary random variables `X₁, ..., X_s` dominated in product moments by independent
  binary random variables `Y₁, ..., Y_s` with `μ = E[∑ Y_i]`, the paper writes that for `σ ≥ 6μ`,
  `P(X ≥ σ) ≤ e^{-σ}`. In fact, the Chernoff bound `(e μ / σ)^σ` at `σ = 6μ` evaluates to
  `(e / 6)^σ ≈ e^{-0.7918 σ}`, which is strictly larger than `e^{-σ}` (`2^{-σ}` holds at `6μ`,
  whereas `e^{-σ}` requires `e μ / σ ≤ e^{-1}`, i.e., `σ ≥ e^2 μ ≈ 7.389 μ`, or using the exact
  `e^{σ - μ} (μ / σ)^σ` bound, `σ ≥ 6.814 μ`, e.g., `σ ≥ 7μ`).
- **Counterexample**: `Papers.arxiv_2303_15367.erratum_concentration_six_mul_counterexample`
  (`Papers/arxiv_2303_15367/Errata.lean`) constructs i.i.d. `X_i = Y_i ~ Ber(1/1000)` on
  `30,000` coordinates (`μ = 30`, `σ = 180 = 6μ`) and proves `e^{-180} < P(∑ X_i ≥ 180)`.
- **Formalization**: `BernoulliDomination.lean` proves the exact multiplicative bound
  `chernoff_upper_of_prod_dom`, the `σ ≥ 6μ → P(X ≥ σ) ≤ 2^{-σ}` bound
  (`chernoff_upper_two_pow_of_six_mul`), and the `σ ≥ 7μ → P(X ≥ σ) ≤ e^{-σ}` bound
  (`chernoff_upper_exp_of_seven_mul`), which yields all downstream results unchanged.

---

### 2. Constant `6pΔ` in the Upward Percolation Lemma (Lemma 3.9)

- **Compiled location**: Lemma 3.9 (`HuPi23.tex:811-819`, `arXiv:2303.15367v1`).
- **Issue**: Because Lemma 3.9 invokes the `σ ≥ 6μ → e^{-σ}` clause of
  Theorem 3.3 in the base case `f = 1`, the hypothesis `s ≥ max{6pΔ, 3 ln Δ}` does not
  imply `P(root activated) ≤ e^{-s^{⌈f/2⌉}}` at `f = 1`.
- **Counterexample**: `Papers.arxiv_2303_15367.erratum_percolation_six_mul_counterexample`
  (`Papers/arxiv_2303_15367/Errata.lean`) takes `f = 1`, `Δ = 30,000`, `p = 1/1000`, `s = 180`
  (satisfying `s ≥ max{6pΔ, 3 ln Δ}`) with i.i.d. `Ber(1/1000)` leaves and proves
  `e^{-180} < P(upwardActive 30000 180 1 = true)`.
- **Formalization**: Replacing `6pΔ` by `7pΔ` (`s ≥ max{7pΔ, 3 ln Δ}`) yields the exact conclusion
  `exp(-s^{⌈f/2⌉})` (`percolation_bernoulliDominated`, `percolation_root_bound` in
  `BernoulliDomination.lean`) as well as the boosted `⌈2f/3⌉` bound
  (`percolation_root_bound_two_thirds`) used in `HighGirthThawing.lean` to obtain the exact
  `O((ln n)^2)`-looseness in Theorem 2.8.

---

### 3. Missing Minimum-Degree Hypothesis in the Colouring Count Lower Bound (Theorem 2.12)

- **Compiled location**: Theorem 2.12 (`HuPi23.tex:530-537` and proof at `HuPi23.tex:1297-1324`, `arXiv:2303.15367v1`).
- **Issue**: Theorem 2.12 asserts that for every `n`-vertex graph `G` of maximum degree
  `Δ`, neighbourhood average degree at most `d ≤ Δ/6 - 1`, `ρ = Δ / (d + 1)` (note also a
  typographical `f` in place of `ρ` in the displayed statement at line 531 and its Appendix
  restatement at line 1298), and list assignment
  `L` with `|L(v)| ≥ (1 + 1 / ln ρ) q_v` where
  `q_v ≥ (1 + 1 / ln ρ) deg(v) / W(deg(v) / ((d + 1) (ln ρ)^3))`, the number of proper
  `L`-colourings satisfies `|C_L(G)| ≥ (q / √(D / (d + 1)))^n`, where `q = (∏ q_v)^{1/n}` and
  `D = (∏ deg(v))^{1/n}`. In the proof at `HuPi23.tex:1319-1324`, the step
  `W(deg(v) / ℓ) ≤ ln(deg(v) / (d + 1))` (with `ℓ = (d + 1) (ln ρ)^3`) is equivalent to
  `deg(v) / ℓ ≤ (deg(v) / (d + 1)) ln(deg(v) / (d + 1))`, i.e.,
  `deg(v) ≥ exp(1 / (ln ρ)^3) · (d + 1)`. When `deg(v)` is smaller than `d + 1`, the ratio
  `D / (d + 1)` can drop below `1`, making `q / √(D / (d + 1)) > q` and causing the claimed lower
  bound to exceed the trivial upper bound `∏ |L(v)|`.
- **Counterexample**: `Papers.arxiv_2303_15367.erratum_count_missing_min_degree_counterexample`
  (`Papers/arxiv_2303_15367/Errata.lean`) constructs the triangle-free star graph `K_{1,600}`
  (`n = 601`, `Δ = 600`, `d = 99`, `ρ = 6`, all vertices having `1 ≤ deg(v) ≤ 600`) with tight
  `q_v` and `|L(v)| = ⌈(1 + 1 / ln 6) q_v⌉`, and proves
  `|C_L(K_{1,600})| < (q / √(D / 100))^{601}`.
- **Formalization**: `LocalListAndCounting.lean` proves both the unconditional exponential-average and
  Lambert-W lower bounds valid for every finite graph without any minimum-degree hypothesis
  (`coloring_count_lower_bound_exp_avg`, `coloring_count_lower_bound_lambertW`) and the exact
  geometric-mean paper formula `coloring_count_lower_bound` under the sharp minimum-degree
  hypothesis `deg(v) ≥ exp(1 / (ln ρ)^3) · (d + 1)` (which holds automatically for all
  `Δ`-regular graphs with `d ≤ Δ/6 - 1`, carrying `relativeFreeEnergy_ge_one_sub` intact).

---

### 4. Conditioning on Extensions to `G` vs `G \ {v}` in Molloy's List Concentration (Lemma 3.7)

- **Compiled location**: Lemma 3.7 (`HuPi23.tex:741-749` and proof at `HuPi23.tex:1352-1370`, `arXiv:2303.15367v1`).
- **Issue**: Given a triangle-free graph `G`, a vertex `v ∈ V(G)`, and a proper `k`-colouring
  `σ₀` of `G \ ({v} ∪ N(v))`, the statement of Lemma 3.7 considers a uniformly
  random extension `σ` of `σ₀` to `G` (rather than `G \ {v}`). In the proof (Appendix,
  `HuPi23.tex:1354-1363`), the negative-correlation inequality
  (`P(E_c ∩ E_{c'}) ≤ P(E_c) P(E_{c'})`) and the subsequent coupling inequality
  (`P(⋀_{y ∈ Y} E_y | ¬E_x) ≥ P(⋀_{y ∈ Y} E_y)`) rely on
  the colours of `N(v)` being conditionally independent given `σ₀`. While this holds for uniform
  extensions to `G \ {v}` (since `N(v)` is an independent set), conditioning on valid extensions
  to `G` introduces a size-biasing weight `|L_σ(v)|` on `σ|_{G \ {v}}`, which breaks conditional
  independence and can reverse the correlation between the events `E_c = {c ∉ L_σ(v)}`.
- **Counterexample**: `Papers.arxiv_2303_15367.erratum_mol_list_conc_full_graph_pos_corr_counterexample`
  (`Papers/arxiv_2303_15367/Errata.lean`) takes the 5-vertex path `P₅` with `k = 3`, `v = 2`,
  and boundary colouring `σ₀(0) = 2`, `σ₀(4) = 0`. Among the `5` valid extensions to `P₅`,
  `P_G(E₀) = P_G(E₂) = 2/5` while `P_G(E₀ ∩ E₂) = 1/5 > 4/25 = P_G(E₀) P_G(E₂)` (and
  `P_G(E₂ ∩ E₀^c) = 1/5 < 6/25 = P_G(E₂) P_G(E₀^c)`), giving a counterexample to both the
  negative-correlation inequality and the coupling inequality for extensions to `G`.
- **Formalization**: `ListConcentration.lean` proves `mol_list_conc_delete` for uniform extensions to
  `G \ {v}` — which is exactly what Corollary 3.8 (`exp_list_conc`, `exp_list_conc_lt`)
  uses — and then transfers the tail bound back to the full graph `G` via size-biasing
  (`prob_availCountK_le_of_delete_card_ge`, `exp_list_conc_full_graph_half`) to prove
  Theorem 2.7 (`triangle_free_loose_and_thawed`) verbatim.

## Source & Attribution

- **Title**: *Uniformly Random Colourings of Sparse Graphs*
- **Author(s)**: Eoin Hurley, François Pirot
- **Copyright**: Copyright © 2023 Eoin Hurley, François Pirot (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2303.15367 (`arXiv:2303.15367v1`); DOI: https://doi.org/10.1145/3564246.3585242; arXiv math.CO (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the accompanying [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a complete Lean 4 formalization of Eoin Hurley and François Pirot,
*Uniformly Random Colourings of Sparse Graphs* (`arXiv:2303.15367v1`, compiled source
`HuPi23.tex`). All declarations live in
`namespace Papers.arxiv_2303_15367` and are proved exclusively under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`), with zero additional axioms or `sorry`.

Four minor formalization notes in `arXiv:2303.15367v1` (Theorem 3.3, Lemma 3.9,
Theorem 2.12, and Lemma 3.7) were discovered during formalization; each is documented in
`## Formalization Notes` together with a machine-checked counterexample in `Errata.lean` and a sharp repaired
theorem that carries all downstream results of the paper intact.

## Module Structure

| Module | Contents |
| --- | --- |
| [`Papers/arxiv_2303_15367/Defs.lean`](Papers/arxiv_2303_15367/Defs.lean) | Proper `L`-colourings and `k`-colourings (`listColoringSet`, `kColoringSet`), uniform colouring measures, available colour lists (`availColors`, `availCount`, `availColorsK`, `availCountK`), extension-counting identities, local neighbourhood sparsity predicates (`HasNeighborhoodAvgDegreeAtMost`, `HasNeighborhoodEdgesAtMost`), solution-space geometry (`distanceColoringGraph`, `SameCluster`, `IsLoose`, `IsThawed`, `IsRigid`, `IsFrozenAt`), `IsBernoulliDominated`, free energy, and the paper's two open conjectures (`TriangleFreeGiantClusterConjecture`, `GrowingGirthFreeEnergyConjecture`). |
| [`Papers/arxiv_2303_15367/CouponCollector.lean`](Papers/arxiv_2303_15367/CouponCollector.lean) | Convexity of `z ↦ z exp(-C/z)` (`couponConvexFun`), greedy list-colouring probability (Lemma A.1), Generalised Coupon-Collector Lemma (Lemma A.2), Coupon-Collector Lemma (Lemmas 1.2 & 3.1), simplified triangle-free main theorem (Theorem 1.1), and the deterministic good-colouring corollary (Corollary 3.2). |
| [`Papers/arxiv_2303_15367/BernoulliDomination.lean`](Papers/arxiv_2303_15367/BernoulliDomination.lean) | Product-moment Chernoff upper bounds (Theorem 3.3 exact + repaired `6μ → 2^{-σ}` and `7μ → e^{-σ}` forms), renormalization of `Ber(p)`-domination (Corollary 3.5), lower-tail Chernoff bound under negative correlation of complements (Lemma A.3), and upward percolation on `Δ`-ary trees (`upwardActive`, repaired Lemma 3.9, and the boosted `⌈2f/3⌉` exponent bound `percolation_root_bound_two_thirds`). |
| [`Papers/arxiv_2303_15367/LocalListAndCounting.lean`](Papers/arxiv_2303_15367/LocalListAndCounting.lean) | Local list-colouring main theorem (Theorem 2.10, both continuous Lambert-W form and `deg ≥ 1` form, plus full-graph expectation remark), Pirot–Sereni doubling regularization and Vu's local-density choosability bound (Corollary 2.11), lower bounds on proper `L`-colourings (Theorem 2.12, unconditional exponential-average and Lambert-W forms plus repaired minimum-degree geometric-mean form), and the relative free-energy lower bound (`relativeFreeEnergy_ge_one_sub`). |
| [`Papers/arxiv_2303_15367/ListConcentration.lean`](Papers/arxiv_2303_15367/ListConcentration.lean) | Independent-set short-list `Ber(p)`-domination (Theorem 3.6), Molloy's resampling-coupling list-size concentration on `G \ {v}` (Lemma 3.7), exponential list-size concentration (Corollary 3.8) and size-biased full-graph bound, deterministic neighbour-recolouring lemma, and local recolouring of triangle-free graphs (Theorem 2.7). |
| [`Papers/arxiv_2303_15367/HighGirthThawing.lean`](Papers/arxiv_2303_15367/HighGirthThawing.lean) | High-girth BFS-layer independence and unique-parent tree structure, independent-set single-vertex recolouring reachability, deterministic bottom-up layer recolouring, upward-percolation domination on padded `(Δ - 1)`-ary trees, and `O((ln n)^2)`-looseness and `1`-thawedness w.h.p. for high-girth graphs (Theorem 2.8, finite-`n` `1 - 1/n` and asymptotic `Filter.Tendsto` forms). |
| [`Papers/arxiv_2303_15367/Constructions.lean`](Papers/arxiv_2303_15367/Constructions.lean) | Self-contained proof of the Bonamy–Bousquet–Perarnau high-girth regular frozen-colouring construction via `SL₂(ℤ)` ping-pong and modular lifts of `K_{d+1}` (Proposition 3.10), remainder-graph construction, and disjoint-union graphs with `Θ(n)` `1`-frozen vertices w.h.p. (Proposition 3.11, in probability, counting-ratio, and asymptotic `Filter.Tendsto` forms). |
| [`Papers/arxiv_2303_15367/Errata.lean`](Papers/arxiv_2303_15367/Errata.lean) | Machine-checked counterexamples refuting the four minor formalization notes in `arXiv:2303.15367v1` (`erratum_concentration_six_mul_counterexample`, `erratum_percolation_six_mul_counterexample`, `erratum_count_missing_min_degree_counterexample`, `erratum_mol_list_conc_full_graph_pos_corr_counterexample`). |

## Paper-to-Lean Result Index

- **Theorem 1.1 (`thm:main_simp`)**: `main_simp`, `main_simp_full_graph` (`CouponCollector.lean`)
- **Lemma 1.2 / 3.1 (`lem:coupon-collector`)**: `coupon_collector`, `det_coupon_collector_finset`, `det_coupon_collector_finset_fin` (`CouponCollector.lean`)
- **Definitions 2.1–2.2 (solution-space geometry)**: `distanceColoringGraph`, `SameCluster`, `IsLoose`, `IsThawed`, `IsRigid`, `IsFrozenAt` (`Defs.lean`)
- **Theorem 2.7 (`thm:recol`)**: `triangle_free_loose_and_thawed` (`ListConcentration.lean`)
- **Theorem 2.8 (`thm:girth-thawed`)**: `high_girth_loose_and_thawed_prob`, `high_girth_loose_and_thawed_whp` (`HighGirthThawing.lean`)
- **Conjecture 2.9**: `TriangleFreeGiantClusterConjecture` (`Defs.lean`)
- **Theorem 2.10 (`thm:main`)**: `local_list_coloring_main`, `local_list_coloring_main_of_min_deg_pos`, `local_list_coloring_main_full_graph` (`LocalListAndCounting.lean`)
- **Corollary 2.11 (`cor:vu`)**: `cor_vu` (`LocalListAndCounting.lean`)
- **Theorem 2.12 (`thm:count`)**: `coloring_count_lower_bound_exp_avg`, `coloring_count_lower_bound_lambertW`, `coloring_count_lower_bound` (repaired; see `## Formalization Notes`), `relativeFreeEnergy_ge_one_sub` (`LocalListAndCounting.lean`)
- **Conjecture 2.14**: `GrowingGirthFreeEnergyConjecture` (`Defs.lean`)
- **Corollary 3.2 (`cor:find_good_col`)**: `exists_good_coloring_of_few_short_lists`, `exists_good_coloring_fin_of_few_short_lists` (`CouponCollector.lean`)
- **Theorem 3.3 (`thm:concentration`)**: `chernoff_upper_of_prod_dom`, `chernoff_upper_two_pow_of_six_mul`, `chernoff_upper_exp_of_seven_mul` (repaired; see `## Formalization Notes`) (`BernoulliDomination.lean`)
- **Definition 3.4 (Bernoulli-domination)**: `IsBernoulliDominated` (`Defs.lean`)
- **Corollary 3.5 (`cor:renorm_ber`)**: `IsBernoulliDominated.renorm_ge`, `IsBernoulliDominated.renorm_gt`, `IsBernoulliDominated.renorm_exp_of_seven_mul`, `IsBernoulliDominated.renorm_two_pow_of_six_mul` (`BernoulliDomination.lean`)
- **Theorem 3.6 (`cor:ind_set_corr`)**: `ind_set_short_lists_bernoulliDominated` (`ListConcentration.lean`)
- **Lemma 3.7 (`lem:MOL-list-conc`)**: `mol_list_conc_delete` (repaired to `G \ {v}`; see `## Formalization Notes`) (`ListConcentration.lean`)
- **Corollary 3.8 (`cor:exp-list-conc`)**: `exp_list_conc`, `exp_list_conc_lt`, `exp_list_conc_full_graph_half` (`ListConcentration.lean`)
- **Lemma 3.9 (`lem:percolation`)**: `percolation_bernoulliDominated`, `percolation_root_bound`, `percolation_root_bound_two_thirds` (repaired `7 p Δ`; see `## Formalization Notes`) (`BernoulliDomination.lean`)
- **Proposition 3.10 (`prop:k-lift`, Bonamy–Bousquet–Perarnau)**: `exists_regular_highGirth_frozen_coloring` (`Constructions.lean`)
- **Proposition 3.11 (`prop:frozen`)**: `exists_regular_highGirth_linear_frozen_whp`, `exists_regular_highGirth_linear_frozen_card_ratio`, `exists_regular_highGirth_linear_frozen_tendsto` (`Constructions.lean`)
- **Lemma A.1 (`lem:maxdeg`)**: `isListColorable_of_deg_lt_card`, `prob_forall_ne_ge_prod_mem_of_deg_lt_card`, `prob_forall_ne_ge_prod_of_deg_lt_card` (`CouponCollector.lean`)
- **Lemma A.2 (`lem:coupon-collector-gen`)**: `det_generalized_coupon_collector`, `generalized_coupon_collector`, `generalized_coupon_collector_range` (`CouponCollector.lean`)
- **Lemma A.3 (`lem:chernoff`)**: `chernoff_lower_of_neg_corr_complement` (`BernoulliDomination.lean`)

## Scope Notes

- Background survey results cited in Section 2 for context (Theorems 2.3–2.6 and Theorem 2.13)
  and the informal meta-assumption (Hypothesis 1) are not used in the paper's proofs and are
  not formalized.
- Proposition 3.10 (cited from Bonamy–Bousquet–Perarnau 2021) is proved from scratch in
  `Constructions.lean` rather than axiomatized, so the entire formalization depends only on
  standard Lean axioms.
