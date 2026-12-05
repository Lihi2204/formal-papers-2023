# Exact Hole-Induced $SU(N)$ Flavor-Singlets in Certain $U=\infty$ $SU(N)$ Hubbard Models (`arXiv:2307.09500v1`)

Lean 4 formalization of Kyung-Su Kim and Hosho Katsura, *"Exact hole-induced $SU(N)$ flavor-singlets in certain $U=\infty$ $SU(N)$ Hubbard models"* (`arXiv:2307.09500v1`, *Phys. Rev. Research* **6**, 013307 (2024), DOI `10.1103/PhysRevResearch.6.013307`).

## Overview & Scope

All definitions, Hamiltonians, symmetry arguments, Perron–Frobenius theorems, corollaries, appendices, and concrete lattice examples in `arXiv:2307.09500v1` are formalized inside `namespace Papers.arxiv_2307_09500` unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

* **Fermionic Fock space and $U=\infty$ Hubbard Hamiltonian** (`FockSpace.lean`, `HubbardModel.lean`, `FockInner.lean`): exterior-algebra realization `FockSpace V N` of $N$-flavor spinless/fermionic creation and annihilation operators satisfying the canonical anticommutation relations, Gutzwiller projection `gutzwillerProj`, Euclidean inner product `fockInner`, and self-adjointness of `hubbardOp G params` on the single-hole subspace `SingleHoleSubspace`.
* **Single connected subgraph (Section II & Fig. 1)**: single-hole connectivity criterion `SatisfiesConnectivityCondition`, graph sufficiency criteria for $K_{N+1}$ and $(N+1)$-cycles with a triangle chord (`satisfiesConnectivityCondition_top`, `satisfiesConnectivityCondition_of_cycle_and_chord`), flavor-balanced Perron–Frobenius analysis via `PaperLib.LinearAlgebra.Matrix.MetzlerSpectral`, global $SU(N)$ symmetry lift, and uniqueness of the strictly positive `flavorSingletState` ground state (`subgraph_ground_state_flavor_singlet`).
* **Subgraph trees (Section III & Fig. 2)**: bipartite block-incidence graph `incidenceGraph`, subgraph tree structure `SubgraphTree`, site-count formula $N \cdot N_{\mathrm{SG}} + 1$, unique $N$-mer covering `SubgraphTree.nMer`, block-balanced permutations `TreePerm`, Perron–Frobenius spectral theorem on `-hubbardTreeMatrix`, block-local $SU(N)$ sector induction, and uniqueness of the $SU(N)$ flavor-singlet covering (`|i, FSC⟩`) ground state (`subgraphTree_ground_state_fsc`).
* **$SU(N)$ $t$–$J$ model and Appendix C Casimir bound (Section IV & Appendix C)**: site-flavor exchange operators, Gell-Mann generators `gellMannGenerators` with completeness identity, three-site singlet hopping `singletHoppingOp`, full $SU(N)$ $t$–$J$ Hamiltonian `tjOp`, subgraph Casimir lower bound `blockCasimirDiffOp_lower_bound`, single-subgraph Corollary 1 (`tjModel_subgraph_ground_state`), and subgraph-tree Corollary 2 (`tjModel_subgraphTree_ground_state`).
* **Non-local raising/lowering operators, particle-hole duality & concrete models**: Appendix B operator equivalence `scriptSOp_eq_treeFlavorRaiseLower_singleHole` and single-hole commutator identities (`AppendixB.lean`), Section V particle-hole and bipartite gauge duality (`Duality.lean`), effective tight-binding correspondence for $V(\{n_i\}) = 0$ (`TightBinding.lean`), and explicit ground-state solutions for Fig. 1(a)–(d) and the 13-site Fig. 3 $SU(3)$ Husimi tree (`Examples.lean`).

See `## Formalization Notes` for two formalization notes identified in `arXiv:2307.09500v1` together with their Lean 4 witnesses and fixes.

## Module Map

* `Papers/arxiv_2307_09500.lean`: root export module importing all 23 submodules below.
* `Papers/arxiv_2307_09500/FockSpace.lean`: exterior-algebra `FockSpace`, CAR, number ops, `SingleHoleSubspace`.
* `Papers/arxiv_2307_09500/HubbardModel.lean`: `HubbardParams`, `gutzwillerProj`, `hubbardOp`, `signedPermState`.
* `Papers/arxiv_2307_09500/FockInner.lean`: `fockInner`, adjointness of creation/annihilation and `hubbardOp`.
* `Papers/arxiv_2307_09500/SingleSubgraph/FlavorSinglet.lean`: `|i, FS⟩` (`flavorSingletState`), orthonormality, $S_N$ span.
* `Papers/arxiv_2307_09500/SingleSubgraph/Connectivity.lean`: `HopStep`, `SatisfiesConnectivityCondition`, Fig. 1(a),(c) criteria.
* `Papers/arxiv_2307_09500/SingleSubgraph/FlavorBalanced.lean`: `FlavorBalancedSubspace`, Perron–Frobenius ground state.
* `Papers/arxiv_2307_09500/SingleSubgraph/GroundState.lean`: global $SU(N)$ symmetry lift and `subgraph_ground_state_flavor_singlet`.
* `Papers/arxiv_2307_09500/SubgraphTree/Covering.lean`: `incidenceGraph`, `SubgraphTree`, site count, unique $N$-mer covering.
* `Papers/arxiv_2307_09500/SubgraphTree/BlockBalanced.lean`: `TreePerm`, `TreeBalancedSubspace`, `flavorSingletCovering`.
* `Papers/arxiv_2307_09500/SubgraphTree/PerronFrobenius.lean`: `TreeHopStep`, irreducibility and $S_N^{N_{\mathrm{SG}}}$ symmetry of `-H_P`.
* `Papers/arxiv_2307_09500/SubgraphTree/GroundState.lean`: block-local $SU(N)$ sector lift, `subgraphTree_ground_state_fsc`, `exists_subgraphTree_K3`.
* `Papers/arxiv_2307_09500/TJModel/Operators.lean`: `siteFlavorSwapOp`, `gellMannGenerators`, Eq. (17) Heisenberg identity.
* `Papers/arxiv_2307_09500/TJModel/Casimir.lean`: `singletHoppingOp`, `TJParams`, `tjOp`, Eq. (18) matrix elements.
* `Papers/arxiv_2307_09500/TJModel/BlockFlavor.lean`: block $\mathfrak{sl}_N$ algebra and weight decomposition.
* `Papers/arxiv_2307_09500/TJModel/Bounds.lean`: Appendix C Casimir lower bound `blockCasimirDiffOp_lower_bound`.
* `Papers/arxiv_2307_09500/TJModel/Symmetry.lean`: global/block $SU(N)$ commutation and single-hole basis actions of `tjOp`.
* `Papers/arxiv_2307_09500/TJModel/SubgraphGroundState.lean`: Corollary 1 (`tjModel_subgraph_ground_state`) & line-357 sign witness.
* `Papers/arxiv_2307_09500/TJModel/ReducedTree.lean`: reduced `hubbardOp + totalSingletHoppingOp` ground state on trees.
* `Papers/arxiv_2307_09500/TJModel/GroundState.lean`: Corollary 2 (`tjModel_subgraphTree_ground_state`).
* `Papers/arxiv_2307_09500/Duality.lean`: `particleHoleEquiv`, `bipartiteGaugeEquiv`, `bipartite_particleHole_symmetry`.
* `Papers/arxiv_2307_09500/AppendixB.lean`: non-local operator `scriptSOp` and single-hole projected commutators.
* `Papers/arxiv_2307_09500/TightBinding.lean`: `tightBindingMatrix` equivalence (`Vpot = 0`) on subgraphs and trees.
* `Papers/arxiv_2307_09500/Examples.lean`: Fig. 1(a)–(d) and Fig. 3 13-site $SU(3)$ Husimi tree solutions and cubic proof.
* `## Formalization Notes`: formalization notes record for `arXiv:2307.09500v1`.
* Shared spectral prerequisite: `PaperLib.LinearAlgebra.Matrix.MetzlerSpectral`.

## Paper-to-Lean Correspondence

| Paper Location (`arXiv:2307.09500v1`) | Mathematical Content | Lean Declaration(s) |
| --- | --- | --- |
| Sec. II, Eqs. (1)–(3) | $U=\infty$ $SU(N)$ Hubbard Hamiltonian & single-hole space | `hubbardOp`, `SingleHoleSubspace`, `FlavorBalancedSubspace` |
| Sec. II, Eqs. (4)–(5) | Signed permutations and $SU(N)$ flavor-singlet states `\|i, FS⟩` | `signedPermState`, `flavorSingletState` |
| Sec. II, Eqs. (6)–(9) | Single-hole connectivity and flavor-balanced Perron–Frobenius | `SatisfiesConnectivityCondition`, `flavorBalanced_ground_state_is_flavorSinglet` |
| Sec. II, Main Lemma, Eq. (10) | Unique flavor-singlet ground state on `(N+1)`-site graph | `subgraph_ground_state_flavor_singlet` |
| Fig. 1(a)–(d) | $K_4$, $K_5$, 5-cycle+chord criteria & $K_4$ uniform ground state | `fig1a_K4_connectivity`, `fig1b_K5_connectivity`, `fig1c_ground_state_witness`, `fig1d_K4_uniform_ground_state` |
| Sec. III & Fig. 2(c) | Subgraph tree, $N\cdot N_{\mathrm{SG}}+1$ sites, unique $N$-mer covering | `SubgraphTree`, `SubgraphTree.card_verts`, `SubgraphTree.existsUnique_nMer` |
| Sec. III, Eqs. (11)–(15) | `\|i, FSC⟩` states & unique FSC ground state on subgraph trees | `flavorSingletCovering`, `subgraphTree_ground_state_fsc` |
| Fig. 3 & tight-binding ($V=0$) | 13-site $SU(3)$ Husimi tree, `tightBindingMatrix`, cubic $E_0=-\lambda$ | `subgraphTree_ground_energy_eq_tightBinding`, `fig3SubgraphTree`, `fig3_ground_energy_cubic_and_erratum` |
| Sec. IV, Eqs. (16)–(18) | $SU(N)$ $t$–$J$ Hamiltonian, Heisenberg swap, 3-site singlet hop | `tjOp`, `heisenbergBondOp_eq_sun_generators`, `fockInner_singletHoppingOp_signedPermState` |
| Sec. IV, Corollaries 1 & 2 | Exact `FS` / `FSC` ground states of `tjOp` on subgraphs & trees | `tjModel_subgraph_ground_state`, `tjModel_subgraphTree_ground_state` |
| Sec. V (`sec:discussion`) | Particle-hole + bipartite gauge duality (`t ↦ t`) | `particleHoleEquiv`, `bipartiteGaugeEquiv`, `bipartite_particleHole_symmetry`, `bipartite_particleHole_symmetry_su2` |
| Appendix B | Non-local $SU(2)$ operators $\hat{\mathscr{S}}_s^\pm$ and single-hole commutators | `scriptSOp`, `scriptSOp_eq_treeFlavorRaiseLower_singleHole`, `singleHoleProj_comp_commutator_hubbardOp` |
| Appendix C, Eqs. (19)–(20) | Subgraph Casimir lower bound $-\frac{N^2-1}{2}$ & equality on singlets | `blockCasimirDiffOp_lower_bound`, `block_heisenberg_casimir_lower_bound`, `blockCasimirDiffOp_flavorSingletCovering` |

## Formalization Notes

This file records statements in the compiled LaTeX source `main.tex` (`arXiv:2307.09500v1`, Kyung-Su Kim and Hosho Katsura, *"Exact hole-induced $SU(N)$ flavor-singlets in certain $U=\infty$ $SU(N)$ Hubbard models"*) that do not hold as stated under the paper's standing assumptions, together with compiling Lean 4 counterexamples and verified repairs.

### 1. Sign omission in the inline definition of $\hat{K}_{ijk}$ (Section IV, line 357)

* **Source location**: `main.tex` (`arXiv:2307.09500v1`), Section IV, line 357.
* **Statement in source**: The inline equation reads
  $$\hat{K}_{ijk} \equiv K_{ijk} \sum_{1 \le a < b \le N} \hat{\Delta}_{jk}^{ab\dagger} \hat{\Delta}_{ij}^{ab},$$
  omitting the leading minus sign `-`, whereas Eq. (16) (line 347) explicitly specifies `- \sum_{\langle i,j,k \rangle} \hat{K}_{ijk}` (so the total Hamiltonian includes `-K_{ijk} \sum_{a<b} \hat{\Delta}_{jk}^{ab\dagger} \hat{\Delta}_{ij}^{ab}`) and Eq. (18) (line 390) gives the negative off-diagonal matrix element `-K_{ijk}/2 < 0` for `K_{ijk} > 0`.
* **Counterexample and formalization**:
  * In `Papers/arxiv_2307_09500/TJModel/SubgraphGroundState.lean`, `Papers.arxiv_2307_09500.inline_K_sign_omission_counterexample` constructs the `K_3` (`SU(2)`, `N = 2`, `K = 1`) model without the leading minus sign (`unflippedK`) and proves that its off-diagonal signed-permutation matrix element equals `+1/2 > 0`, lowering the expectation value of a sign-alternating state below that of the symmetric superposition.
  * Including the leading minus sign in `singletHoppingOp` (`Papers/arxiv_2307_09500/TJModel/Casimir.lean`) yields Eq. (18) (`fockInner_singletHoppingOp_signedPermState`, `-K_{ijk}/2`) and makes Corollaries 1 and 2 (`tjModel_subgraph_ground_state` and `tjModel_subgraphTree_ground_state`) hold as stated.

### 2. Numerical rounding error in the Fig. 3 ground-state energy caption (line 471)

* **Source location**: `main.tex` (`arXiv:2307.09500v1`), caption of Fig. 3, line 471.
* **Statement in source**: For the 13-site 4-tetrahedron $SU(3)$ Husimi tree with uniform hopping $t > 0$ and zero potential $V(\{n_i\}) = 0$, the Fig. 3 caption reports the ground-state energy as `E_0 = -4.1326383` (in units of $t$).
* **Counterexample and formalization**:
  * In `Papers/arxiv_2307_09500/Examples.lean`, `Papers.arxiv_2307_09500.fig3_ground_energy_cubic_and_erratum` combines the exact tight-binding Perron–Frobenius correspondence (`subgraphTree_ground_energy_eq_tightBinding`) with the Intermediate Value Theorem to prove that the exact ground-state energy $E_0 = -\lambda$ is the negative of the largest real root of the cubic $\lambda^3 - 4\lambda^2 - 2\lambda + 6 = 0$, satisfying $-4.1326375 < E_0 < -4.1326374$ ($E_0 \approx -4.132637477\dots$), and strictly proves `E₀ ≠ -4.1326383`.

## Source & Attribution

* **Title**: Exact hole-induced $SU(N)$ flavor-singlets in certain $U=\infty$ $SU(N)$ Hubbard models
* **Author(s) / Creators**: Kyung-Su Kim, Hosho Katsura
* **Copyright notice**: Copyright © 2023 Kyung-Su Kim, Hosho Katsura
* **Source**: `arXiv:2307.09500v1` (https://arxiv.org/abs/2307.09500), published in *Physical Review Research* **6**, 013307 (2024), DOI: https://doi.org/10.1103/PhysRevResearch.6.013307
* **License**: Creative Commons Attribution 4.0 International (CC BY 4.0), https://creativecommons.org/licenses/by/4.0/ (legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
* **Warranty disclaimer**: Provided on an "as-is" basis without warranties of any kind as stated in Section 5 of CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode).
* **Modification / adaptation notice**: Adapted work (AI-generated Lean 4 formalization and accompanying documentation translated from the LaTeX preprint `arXiv:2307.09500v1`).
* **Non-endorsement notice**: No endorsement of this adaptation or its creators by the original authors is implied or claimed.
