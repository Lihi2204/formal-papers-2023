# Anti-Crossings Occurrence as Exponentially Closing Gaps in Quantum Annealing

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the analytical framework, MaxCut anti-crossing / no-anti-crossing theorems, and perturbative validation results from Arthur Braida, Simon Martiel, and Ioan Todinca, *"Anti-crossings occurrence as exponentially closing gaps in Quantum Annealing"* (`arXiv:2304.12872`, DOI `10.1103/PhysRevA.109.022415`).

## Source & Attribution

- **Title**: *Anti-crossings occurrence as exponentially closing gaps in Quantum Annealing*
- **Author(s)**: Arthur Braida, Simon Martiel, Ioan Todinca
- **Copyright**: Copyright © 2023 Arthur Braida, Simon Martiel, Ioan Todinca (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2304.12872 (`arXiv:2304.12872v2`); DOI: https://doi.org/10.1103/PhysRevA.109.022415
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Axioms

All analytical definitions, theorems, lemmas, claims, corollaries, and appendices in `main.tex` (Sections 2, 3, 4.1, 4.2, Appendix A, and Appendix B) are formalized with zero `sorry` under standard Lean axioms. Section 4.3 (`main.tex:412–474`) reports empirical SciPy eigensolver simulations and numerical plots and is outside the scope of formal proof.

## Module Structure

| Module | Paper sections | Summary |
| :--- | :--- | :--- |
| `Papers.arxiv_2304_12872.PerturbativeQA` | Sections 2–3 | Hamiltonians `H_0`, `H_1`, `H(s)`, induced local-minima graph `G_loc`, first-order expansions, Theorem 3.1, Corollary, and AC / NO-AC witnesses |
| `Papers.arxiv_2304_12872.MaxCutDefs` | Section 4 | MaxCut cost and Ising form, symmetry breaking (`FixedConfig`), `⟨H_1⟩_0 = -|E(G)|/2`, single-bit flip law, ground-state uniqueness, `G_loc` degree formula |
| `Papers.arxiv_2304_12872.MaxCutRegular` | Section 4.1 | Claims 1–3 for `d`-regular bipartite graphs and Lemma 4.2 (`d ∉ {2, 4} → deg_max(loc) < 4`) |
| `Papers.arxiv_2304_12872.SpectralTransport` | Section 4.1, Appendix B | Isomorphism invariance of MaxCut spectral quantities, Cauchy–Schwarz spectral-radius bound, and classification of finite connected `2`-regular graphs as `C_n` |
| `Papers.arxiv_2304_12872.RegularCycleCase` | Appendix B.1 | Exact isomorphism `G_loc(C_n) ≃g triangularGrid (n / 2)`, degree/spectral statistics, `d = 2` NO-AC proof, and `C_12` `(n - 1)`-qubit AC counterexample |
| `Papers.arxiv_2304_12872.RegularFourAndMain` | Section 4.1, Appendix B.2 | General `d = 4` NO-AC proof (`λ_0(loc) ≤ 3`), explicit `C_4`-chain family statistics, and Theorem 4.1 |
| `Papers.arxiv_2304_12872.IrregularBipartiteDefs` | Section 4.2 | General bipartite `n · α_T` formula, Claim 2 general-bipartite counterexample, `rectGrid` spectrum, and `irregBipartiteGraph r l k₁ k₂` family |
| `Papers.arxiv_2304_12872.IrregularBipartiteAC` | Section 4.2 | Exact gap `ΔH_1 = 2`, grid embedding into `G_loc`, algebraic threshold equivalence, main AC existence theorem, and `16`-/`18`-vertex instances |
| `Papers.arxiv_2304_12872.PerturbativeValidation` | Appendix A | Walsh–Hadamard eigenbasis of `H_0`, `E_0^(2) = -|E(G)|/16`, `E_gs^(2) = -n/d`, conductance identity `d_avg(loc) = n - φ(loc)`, A.3 counterexample and Cauchy–Schwarz repair |

## Source-to-Lean Statement Mapping

| Paper item (`main.tex`) | Lean declaration(s) |
| :--- | :--- |
| Section 2–3.2 first-order expansions (`main.tex:86–219`) | `Papers.arxiv_2304_12872.rayleigh_initialHamiltonian_initialGroundState`, `rayleigh_targetHamiltonian_initialGroundState`, `rayleigh_initialHamiltonian_basisVec`, `exists_firstExcited_eigenstate` |
| Theorem 3.1 (`main.tex:140–150`) | `Papers.arxiv_2304_12872.theorem_main_crossing` (with witnesses `witness_main_crossing_ac`, `witness_main_crossing_no_ac`) |
| Corollary 3.2 (`main.tex:152–167`) | `Papers.arxiv_2304_12872.corollary_degree_regimes` |
| Section 4 MaxCut Ising form & symmetry breaking (`main.tex:249–253`) | `Papers.arxiv_2304_12872.maxCutEnergy_eq_ising_sum`, `meanEnergy_maxCutEnergy`, `meanEnergy_maxCutFixedEnergy`, `existsUnique_fixed_groundState`, `degree_maxCutLocGraph_eq_card_flippable` |
| Claim 1 (`main.tex:265–268`) | `Papers.arxiv_2304_12872.claim1_regular_bipartite_n_mul_alphaT` |
| Claim 2 (`main.tex:270–273, 311–318`) | `Papers.arxiv_2304_12872.claim2_regular_bipartite_gap_eq_degree` |
| Claim 3 (`main.tex:294–310`) | `Papers.arxiv_2304_12872.claim3_minimal_separator_of_half_degree`, `claim3_regular_counting_contradiction` |
| Lemma 4.2 (`main.tex:330–344`) | `Papers.arxiv_2304_12872.lemma_noac_maxDegree_lt_four` |
| Appendix B.1 (`main.tex:509–527`) | `Papers.arxiv_2304_12872.maxCutLocGraphCycleGraphIsoTriangularGrid`, `appendixB1_cycleGraph_loc_stats`, `case_regular_two_no_ac`, `cycleGraph_twelve_lambdaLoc_gt_n_sub_one_alphaT`, `cycleGraph_twelve_fixed_crossing_ac` |
| Appendix B.2 (`main.tex:528–544`) | `Papers.arxiv_2304_12872.case_regular_four_no_ac`, `appendixB2_c4ChainGraph_stats` |
| Theorem 4.1 (`main.tex:258–261`) | `Papers.arxiv_2304_12872.theorem4_regular_bipartite_no_ac` |
| Section 4.2 (`main.tex:350–410`) | `Papers.arxiv_2304_12872.general_bipartite_n_mul_alphaT`, `counterexample_claim2_general_bipartite`, `firstExcitedGap_irregBipartiteGraph`, `irregBipartiteGraph_grid_embedding_and_lambdaLoc_ge`, `irreg_grid_avgDegree_gt_n_alphaT_iff`, `theorem_irregular_bipartite_ac`, `irreg_boundary_16_and_minimal_18` |
| Appendix A.1 (`main.tex:495`) | `Papers.arxiv_2304_12872.initialHamiltonian_mulVec_walshState`, `dotProduct_walshState`, `card_hammingWeight_eq_choose`, `walsh_overlap_maxCutEnergy`, `secondOrderDeloc_maxCut` |
| Appendix A.2 (`main.tex:497–500`) | `Papers.arxiv_2304_12872.secondOrderGround_eq_sum_neighbors`, `secondOrderGround_regular_bipartite` |
| Appendix A.3 (`main.tex:502–504`) | `Papers.arxiv_2304_12872.locAvgDegree_eq_card_sub_conductanceLoc`, `counterexample_secondOrderLoc_bound`, `counterexample_secondOrderLoc_standing_hypotheses`, `abs_secondOrderLoc_le_maxNeighbor_mul_conductance`, `abs_secondOrderLoc_le_conductance_of_maxNeighbor_le_one` |

## Upstream Library Declarations Reused

This formalization builds directly on `Mathlib` and shared `PaperLib` graph-spectral modules:

- `PaperLib.Combinatorics.SimpleGraph.HammingGraph`: `SimpleGraph.indexedHypercubeGraph`, `SimpleGraph.degree_hammingGraph`, `SimpleGraph.connected_hammingGraph`, `SimpleGraph.indexedHypercubeGraph_adj_iff_exists_update_not`
- `PaperLib.Combinatorics.SpectralGraph.SpectralRadius`: `SimpleGraph.adjSpectralRadius`, `SimpleGraph.adjSpectralRadius_nonneg`, `SimpleGraph.exists_unit_nonneg_eigenvector_adjSpectralRadius`, `SimpleGraph.le_adjSpectralRadius_of_dotProduct_mulVec`, `SimpleGraph.adjSpectralRadius_dotProduct_mulVec_le`, `SimpleGraph.Iso.adjSpectralRadius_eq`
- `PaperLib.Combinatorics.SpectralGraph.MultipartiteSpectrum`: `SimpleGraph.avgDegree_le_adjSpectralRadius`, `SimpleGraph.adjSpectralRadius_le_maxDegree`
- `PaperLib.Combinatorics.SpectralGraph.PrincipalRatio`: `SimpleGraph.adjSpectralRadius_eq_of_isRegularOfDegree`
- `PaperLib.Combinatorics.SpectralGraph.BipartiteSpectrum`: `SimpleGraph.Connected.adjSpectralRadius_coe_lt_of_ne_top`
- `PaperLib.Combinatorics.SpectralGraph.Nosal`: `SimpleGraph.Hom.adjSpectralRadius_le_of_injective`
- `Mathlib.Combinatorics.SimpleGraph.Finite` & `SimpleGraph.Connectivity.Connected`: `SimpleGraph.cycleGraph`, `SimpleGraph.IsBipartite`, `SimpleGraph.Connected`

## Formalization Notes

During formalization of `arXiv:2304.12872`, three statements in `main.tex` required precision adjustments or sharp repairs; each is documented with a compiling counterexample and, where applicable, a repaired theorem under standard Lean axioms.

1. **Symmetry-breaking qubit count `n` vs. `n - 1` on even cycles (`main.tex:249, 251, 526`, `arXiv:2304.12872`).**
   After pinning one vertex `v₀` to break the global bit-flip symmetry of MaxCut, the configuration space `FixedConfig v₀` has `n - 1` free qubits, whereas Section 4.1 and Appendix B.1 evaluate the Theorem 3.1 threshold as `n · α_T = 4` using the full vertex count `n = |V(G)|`. For every `d`-regular bipartite graph with `d ≠ 2`, the strict NO-AC inequality holds under both conventions (`λ₀(loc) < (n - 1) · α_T < n · α_T`). For even cycles (`d = 2`), `λ₀(loc) < 4 = n · α_T` holds for all even `n ≥ 4` (`Papers.arxiv_2304_12872.case_regular_two_no_ac`), whereas under the `(n - 1)`-qubit threshold `C_12` satisfies `λ₀(G_loc(C_12)) ≥ 594880 / 161733 > 11 / 3 = (12 - 1) · α_T`, witnessed by `Papers.arxiv_2304_12872.cycleGraph_twelve_lambdaLoc_gt_n_sub_one_alphaT` (and yielding the `(12 - 1)`-qubit AC crossing chain `0 < s_dl < s_dg < s_lg < 1` in `Papers.arxiv_2304_12872.cycleGraph_twelve_fixed_crossing_ac`). Accordingly, `Papers.arxiv_2304_12872.theorem4_regular_bipartite_no_ac` proves `λ₀(loc) < n · α_T` for all `d ≥ 1` and additionally proves `λ₀(loc) < (n - 1) · α_T` and the strict crossing inequality `s_lg < s_dg` for all `d ≠ 2`.

2. **General-bipartite Claim 2 remark (`main.tex:352`, `arXiv:2304.12872`).**
   Section 4.2 remarks that Claim 2 still applies to arbitrary bipartite graphs with `ΔH_1 = deg_min(G)` whenever `deg_max(loc) > 0`. Without further structural assumptions, a connected bipartite graph can have `deg_min(G) = 2`, `deg_max(loc) > 0`, and `ΔH_1 = 1 < deg_min(G)`: `Papers.arxiv_2304_12872.counterexample_claim2_general_bipartite` verifies this on the `13`-vertex connected bipartite graph `Papers.arxiv_2304_12872.claim2CounterexampleGraph` (two `K_{3,3}` components joined via one degree-`2` cut vertex). For the paper's actual irregular bipartite AC construction `G(r, l, k₁, k₂)`, `ΔH_1 = 2 = deg_min(G)` holds unconditionally (`Papers.arxiv_2304_12872.firstExcitedGap_irregBipartiteGraph`), so the Section 4.2 AC theorem (`Papers.arxiv_2304_12872.theorem_irregular_bipartite_ac`) holds without extra assumptions.

3. **Appendix A.3 local-minima second-order upper bound (`main.tex:503–504`, `arXiv:2304.12872`).**
   Appendix A.3 writes `|E_fs^(2)| ≤ φ(loc) / min_{x ∉ V(G_loc)} |E_fs - E_x|` for a regular `G_loc` with uniform principal eigenvector `|⟨y | FS, 0⟩| = 1 / √|V(G_loc)|`, by bounding `|∑_{y ~ x} ⟨y | FS, 0⟩|²` by `∑_{y ~ x} |⟨y | FS, 0⟩|²`. Because an external state `x ∉ V(G_loc)` can have multiple hypercube neighbors `y ∈ V(G_loc)`, Cauchy–Schwarz introduces a factor `M = max_{x ∉ V(G_loc)} |N_{Q_n}(x) ∩ V(G_loc)|`. On `Q_3` with `G_loc ≅ C_6` (`E(000) = 0`, `E = 1` on `C_6`, `E(111) = 100`), `φ(loc) = 1` and `min_{x ∉ V(G_loc)} |E_fs - E_x| = 1`, yet `|E_fs^(2)| = 49 / 33 > 1` (`Papers.arxiv_2304_12872.counterexample_secondOrderLoc_bound`, with all standing Section 3 and Appendix A.3 assumptions verified in `Papers.arxiv_2304_12872.counterexample_secondOrderLoc_standing_hypotheses`). The sharp repaired bound `|E_fs^(2)| ≤ M · φ(loc) / δ` is proved in `Papers.arxiv_2304_12872.abs_secondOrderLoc_le_maxNeighbor_mul_conductance`, recovering the stated inequality whenever `M ≤ 1` (`Papers.arxiv_2304_12872.abs_secondOrderLoc_le_conductance_of_maxNeighbor_le_one`). (In addition, Appendix A contains two harmless sign conventions that cancel upon taking magnitudes/squares: at `main.tex:495`, `⟨E_b | H_1 | ψ_0⟩ = +1/2` rather than `-1/2` for edge indicators under `H_1 = -∑_{(i,j) ∈ E} (1 - σ_z^(i) σ_z^(j)) / 2`, and at `main.tex:500`, `E_gs = -dn/2` rather than `+dn/2`; the resulting values `E_0^(2) = -|E(G)| / 16`, `|E_0^(2)| / |E_0^(1)| = 1 / 8`, and `|E_gs^(2)| / |E_gs^(0)| = 2 / d²` match the paper.)

## Verification

Build and verify the package with:

```bash
lake build
lake exe module-system Papers.arxiv_2304_12872
lake exe axioms --module Papers.arxiv_2304_12872
lake exe runLinter --no-build
```
