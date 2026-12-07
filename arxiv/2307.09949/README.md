# Improved Mixing Rates of Directed Cycles with Additional Sparse Interconnections

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Balázs Gerencsér and Julien M. Hendrickx, *"Improved Mixing Rates of Directed Cycles with Additional Sparse Interconnections"* (`arXiv:2307.09949v2`, `main_arXiv_2026.tex`).

## Formalization Notes

- In `main_arXiv_2026.tex` (Theorem 6), the displayed formula prints `\lambda(\bar A)` whereas the theorem prose states that the theorem bounds the spectral gap of the reconnected cycle transition matrix $H_n(A_k)$; `thm_main` formalizes `spectralGap (reconnectedCycleMatrix (A m) cfg)` matching the theorem text and Section 5.2 proof.
- The auxiliary point-mass lower bound $\mathbb{P}(\sum_{i=1}^k L_i = n) \ge 1/n$ at $L = n/k$ (cited from Lemma 5 of Gerencsér–Hendrickx 2019 in the proofs of Propositions 12 and 18) is proved from scratch under standard Lean axioms as `exists_arcLengthLaw_sum_eq_ge_inv_natCast` in `ConditionalTail.lean`.

All 21 formalizable definitions, lemmas, propositions, and theorems in `main_arXiv_2026.tex` (`arXiv:2307.09949v2`, Sections 1–5) are formalized faithfully under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Improved Mixing Rates of Directed Cycles with Additional Sparse Interconnections*
- **Author(s)**: Balázs Gerencsér, Julien M. Hendrickx
- **Copyright**: Copyright © 2023 Balázs Gerencsér, Julien M. Hendrickx (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2307.09949 (`arXiv:2307.09949v2`, `math.PR`, submitted `2026-10-19`, updated `2026-10-20`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Compiled source coverage**: All 21 formalizable definitions, lemmas, propositions, and theorems in `main_arXiv_2026.tex` (Sections 1–5, ending at `\end{document}`) are formalized on canonical Mathlib/TauCeti/PaperLib doubly stochastic matrix, Perron–Frobenius irreducibility, spectral gap, discrete probability, multiplicative Chernoff, and Berry–Esseen carriers. Section 6 (`Numerical Analysis`) contains empirical simulation plots whose TikZ data files are un-`\input`ed in `main_arXiv_2026.tex` and is outside formal theorem scope.
- **Figure availability**: `modeldemostepsv3.pdf` (referenced in Figure 1) is absent from the source bundle; Definition 2 (`def:cyclemod` in `main_arXiv_2026.tex`) gives the complete mathematical construction in prose.
- **Intended-domain non-vacuity**: Both main asymptotic theorems (`thm_indep` for $G_L(A_k)$ and `thm_main` for $H_n(A_k)$) are instantiated unconditionally on both a dense expander family (`uniformMatrix`, $\mathcal{A}_{1,0}$) and an explicit sparse expander family from lazy random walks on binary hypercubes (`lazyHypercubeMatrix`, $\mathcal{A}_{\log 2, 1}$, vanishing row-support density $(d + 1) / 2^d \to 0$).

## Module Structure

| Module | Contents |
|:--- |:--- |
| `Papers.arxiv_2307_09949.Models` | `spectralGap`, `classA`, `CycleCutConfig`, `reconnectedCycleMatrix`, `cycleCutLaw`, `shiftedGeometricMeasure`, `arcLengthLaw`, `reconnectedArcsMatrix`, condensed problem (`mem_spectrum_reconnectedArcsMatrix_iff`), irreducibility, spectral regions (`forbiddenRegion`, `smallAngleRegion`, `largeAngleRegion`), `boundedArcEvent`, `epsParam`, `deltaParam`, `arcPoly`, `cosPos` |
| `Papers.arxiv_2307_09949.LowDimensional` | High-probability arc bound $S(M)$, near-unit modulus and small-angle linearization bounds, approximate eigenvector decomposition, deterministic small-angle empirical moment bound, and normalized trace polynomial proximity bound |
| `Papers.arxiv_2307_09949.LargeAngles` | Positive-part cosine anti-concentration for $\mathrm{Geo}(1/L)$, block cosine-loss uniform supremum bound, and disjoint-block Chernoff concentration for $\mathrm{Re}(P(\mu))$ |
| `Papers.arxiv_2307_09949.SparseWitness` | Lazy binary hypercube walk matrices (`lazyHypercubeMatrix`) diagonalized in the Walsh–Hadamard basis, proving $\lambda(A_{2^d}) = 1/d \ge \Delta_{2^d}(\log 2, 1)$ with vanishing edge density |
| `Papers.arxiv_2307_09949.Conditioning` | Exact $\mathrm{Geo}(1/L)$ moments (orders $1$–$4$), first- and second-moment Chebyshev concentration, rotation-augmented positive-composition bijection, irreducibility of $H_n(A)$, and conditioning equivalence |
| `Papers.arxiv_2307_09949.ArcsSpectrum` | Small-angle and large-angle exclusion and main theorem `thm_indep` for $G_L(A)$, with dense and sparse witnesses |
| `Papers.arxiv_2307_09949.ConditionalTail` | Event-level conditioning bridges, point-mass bound $\mathbb{P}(\sum_i L_i = n) \ge 1/n$, Berry–Esseen exceed-average bound $\mathbb{P}(\sum_i L_i \ge n) \ge 2/5$, stochastic monotonicity, and conditional second-moment tail bound |
| `Papers.arxiv_2307_09949.CycleSpectrum` | Small-angle (`prp_smallangle_main`) and large-angle (`prp_largeangle_main_cycle`) exclusion and main theorem `thm_main` for $H_n(A)$, with dense and sparse witnesses |

## Paper-to-Lean Correspondence

| Paper label (`main_arXiv_2026.tex`) | Lean declaration(s) |
|:--- |:--- |
| Definition 1 (`def:spectral_gap`) | `spectralGap`, `spectralGap_eq_sInf_of_isIrreducible`, `le_spectralGap_of_isIrreducible` |
| Definition 2 (`def:cyclemod`) | `CycleCutConfig`, `cutTail`, `cutHead`, `reconnectedCycleMatrix`, `reconnectedCycleMatrix_mem_doublyStochastic`, `cycleCutLaw` |
| Definition 3 (`def:arcmod`) | `shiftedGeometricMeasure`, `arcLengthLaw`, `ArcNode`, `reconnectedArcsMatrix`, `reconnectedArcsMatrix_mem_doublyStochastic` |
| Definition 4 (`def:class_A`) | `deltaGap`, `classA`, `uniformMatrix_mem_classA`, `lazyHypercubeMatrix_mem_classA` |
| Theorem 5 (`thm:indep`) | `thm_indep`, `exists_measureReal_spectralGap_reconnectedArcsMatrix_ge`, `exists_dense_witness_thm_indep`, `exists_sparse_witness_thm_indep` |
| Theorem 6 (`thm:main`) | `thm_main`, `exists_measureReal_spectralGap_reconnectedCycleMatrix_ge`, `exists_dense_witness_thm_main`, `exists_sparse_witness_thm_main` |
| Proposition 7 (`eq:eig_main`) | `cyclicShiftMatrix`, `arcDiagMatrix`, `mem_spectrum_reconnectedArcsMatrix_iff` |
| Lemma 8 (`lem:bound_Li`) | `measureReal_compl_boundedArcEvent_le`, `measureReal_boundedArcEvent_ge`, `tendsto_measureReal_boundedArcEvent_one` |
| Lemma 9 (`lem:muL_abs`) | `exists_norm_pow_sq_ge_one_sub_epsParam`, `tendsto_epsParam_zero` |
| Lemma 10 (`lem:linear_small_angles`) | `exists_smallAngle_linear_approx`, `smallAngle_linear_approx_of_bounds` |
| Lemma 11 (`lem:parallel_1`) | `exists_norm_sq_vecPerp_le_deltaParam`, `tendsto_deltaParam_zero_of_frequently_nonempty_classA` |
| Proposition 12 (`prp:smallangle_main`) | `prop_imposs_small_angles_arclength_of_gt_three_pi`, `prop_imposs_small_angles_arclength`, `exists_measureReal_not_disjoint_smallAngleRegion_arcs_le`, `prp_smallangle_main_of_gt_three_pi_mul`, `prp_smallangle_main`, `exists_measureReal_not_disjoint_smallAngleRegion_cycle_le` |
| Proposition 13 (`prop:small_angles->L_i`) | `exists_smallAngle_empirical_moment_bound_of_mem_spectrum` |
| Lemma 14 (`lm:L Lsq concentration`) | `measureReal_avg_arcLength_le_half`, `measureReal_avg_sq_arcLength_ge_four`, `measureReal_sum_sq_arcLength_gt_four` |
| Lemma 15 (`lem:modelconditioning`) | `map_spectralGap_cycleCutLaw_eq_map_cond_arcLengthLaw`, `cycleCutLaw_spectrum_eq_cond_arcLengthLaw`, `cycleCutLaw_real_spectrum_pred_eq_cond_arcLengthLaw`, `cycleCutLaw_real_spectralGap_ge_eq_cond_arcLengthLaw` |
| Lemma 16 (`lem:exceed_avg_04`) | `exists_measureReal_sum_ge_mul_ge_two_fifths`, `exists_measureReal_sum_ge_natCast_ge_two_fifths` |
| Lemma 17 (`lem:increase_cond_proba`) | `cond_arcLengthLaw_sum_sq_ge_mono_step`, `cond_arcLengthLaw_sum_sq_ge_mono` |
| Proposition 18 (`prp:largeangle_main`) | `prp_largeangle_main_arcs`, `prp_largeangle_main_cycle` |
| Lemma 19 (`lem:Pmu-near-1`) | `exists_norm_one_sub_arcPoly_le_sqrt_deltaParam_of_mem_spectrum` |
| Lemma 20 (`lem:paper_polynomial`) | `exists_largeAngle_arcPoly_re_bound`, `largeAngle_arcPoly_re_compl_bound` |
| Proposition 21 (`prop:P_partial_from_paper` / `prp:cosloss`) | `prp_cosloss_seq`, `prp_cosloss_filter`, `prp_cosloss`, `prp_cosloss_block` |
