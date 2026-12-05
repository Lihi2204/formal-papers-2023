# Formalization of `arXiv:2312.13667v1` — *Calogero-like model without rearrangement symmetry*

## Formalization Notes

All items below concern minor typographical omissions in the compiled LaTeX source `Calogarar.tex` (`arXiv:2312.13667v1`, Miloslav Znojil, *Calogero-like model without rearrangement symmetry*). Each discrepancy is proved on genuine carriers under standard Lean axioms, repaired cleanly, and carried through all downstream results.

### 1. Missing factor `4` on the oblique barriers in `Eq. (14)`

- **Location**: `Calogarar.tex:771-781` (`Eq. (14)`, Section 3.1).
- **Note**: After the orthogonal Jacobi transformation `(R, X, Y) = ((x₀ + x₁ + x₂)/√3, (x₀ - x₁)/√2, (x₀ + x₁ - 2x₂)/√6)` (`Eq. (13)`), the three pairwise particle differences satisfy
  - `(x₀ - x₁)² = 2 X²`,
  - `(x₀ - x₂)² = (√3 Y + X)² / 2`,
  - `(x₁ - x₂)² = (√3 Y - X)² / 2`.
  Hence the symmetric three-body Calogero inverse-square repulsion `2C/(x₀ - x₁)² + 2C/(x₀ - x₂)² + 2C/(x₁ - x₂)²` reduces to
  `C / X² + 4C / (√3 Y - X)² + 4C / (√3 Y + X)²`.
  Lines 778–779 of `Calogarar.tex` omit the factor `4` in the numerators of the last two terms, printing `+ C / (√3 Y - X)² + C / (√3 Y + X)²`. Without those factors `4`, the expression does not equal the symmetric potential and fails to reduce to the polar Pöschl–Teller form `9C / (ρ² sin²(3φ))` used in `Eq. (15)`.
- **Lean 4 counterexample and formalization**:
  - `Papers.arxiv_2312_13667.literalPrintedReducedPotential`: literal printed formula without the factor `4`.
  - `Papers.arxiv_2312_13667.literal_eq14_mismatch_counterexample`: proves under standard Lean axioms that at `x = invJacobiThree 0 1 0` (so `(R, X, Y) = (0, 1, 0)`, inside `openWeylChamber perm231` and away from `collisionLocus 3`) and `C = 1`, `symmetricCalogeroPotential ω 1 x ≠ literalPrintedReducedPotential ω 1 1 0` (`9 + (3/8) ω²` vs. `3 + (3/8) ω²`).
  - `Papers.arxiv_2312_13667.reducedThreeBodyPotential`: amended formula with `4 * C / (√3 Y ± X)²`, verified exact against `symmetricCalogeroPotential` in `symmetricCalogeroPotential_three_eq_reduced` and in polar coordinates in `reducedThreeBodyPotential_polar`.

### 2. Missing factor `4` in the three-wall replacement `Eq. (18)`

- **Location**: `Calogarar.tex:931-941` (`Eq. (18)`, Section 3.2).
- **Note**: When replacing the single coupling `C` by three wall-dependent parameters `(Z₁, Z₂, Z₃)`, lines 932–939 of `Calogarar.tex` inherit the omission from `Eq. (14)`, printing `Z₁ / (√3 Y - X)²` and `Z₂ / (√3 Y + X)²` instead of `4 Z₁ / (√3 Y - X)²` and `4 Z₂ / (√3 Y + X)²`. Consequently, setting `Z₁ = Z₂ = Z₃ = C` in the literal printed formula fails to recover the symmetric potential or the `9 C_eff / sin²(3φ)` separation.
- **Lean 4 counterexample and formalization**:
  - `Papers.arxiv_2312_13667.literalPrintedThreeWallPotential`: literal printed expression from `Eq. (18)`.
  - `Papers.arxiv_2312_13667.literal_eq18_mismatch_counterexample`: proves under standard Lean axioms that `threeWallPotential ω 1 1 1 1 0 ≠ literalPrintedThreeWallPotential ω 1 1 1 1 0`.
  - `Papers.arxiv_2312_13667.literal_eq18_no_symmetric_reduction`: proves that even for equal couplings `(Z₁, Z₂, Z₃) = (1, 1, 1)`, the literal printed angular part is not proportional to `1 / sin²(3φ)` (`21/4` at `φ = π/6` vs. `3` at `φ = π/2`).
  - `Papers.arxiv_2312_13667.threeWallPotential`: amended formula with `4 * Z₁` and `4 * Z₂`, recovering `reducedThreeBodyPotential` at `Z₁ = Z₂ = Z₃ = C` (`threeWallPotential_eq_reduced_of_all_eq`) and establishing `Remark 3` (`remark_three_wall_couplings_break_angular_reduction`).

## Source & Attribution

- **Title**: *Calogero-like model without rearrangement symmetry*
- **Author(s)**: Miloslav Znojil
- **Copyright**: Copyright © 2023 Miloslav Znojil (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2312.13667 (`arXiv:2312.13667v1`); DOI: https://doi.org/10.3390/sym16010027; Symmetry 16 (2024) 0027
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This repository formalizes the mathematical definitions, equations, lemmas, theorems, remark, appendix identities, and chamber-cartography structures of M. Znojil, *Calogero-like model without rearrangement symmetry* (`arXiv:2312.13667v1`, `Calogarar.tex`) in Lean 4 (`Papers.arxiv_2312_13667`).

Two minor typographical omissions of numerical factors `4` on the oblique three-body denominators `(√3 Y ± X)^{-2}` in `Eq. (14)` and `Eq. (18)` are documented, shown not to hold as stated via counterexample, and repaired cleanly across all downstream proofs in `## Formalization Notes`.

## Module Map

- [Papers/arxiv_2312_13667.lean](Papers/arxiv_2312_13667/): Root umbrella importing all eight paper modules.
- [Papers/arxiv_2312_13667/Basic.lean](Papers/arxiv_2312_13667/Basic.lean): Coupling parametrization `C = ℓ(ℓ + 1)` and principal branch `ℓ(C) = -1/2 + √(1/4 + C)` (`Eq. (5)`), open and closed Weyl chambers `W_a ⊂ ℝ^A`, collision hyperplanes and Lebesgue null-measure collision locus, center-of-mass-free subspace `comFreeSubspace`, and the symmetric and Weyl-chamber-dependent Calogero operators (`Eq. (1)`, `Eq. (21)`–`(22)`).
- [Papers/arxiv_2312_13667/TwoBody.lean](Papers/arxiv_2312_13667/TwoBody.lean): Sections 1–2 and Appendix (`A = 2`). Jacobi coordinate separation (`Eq. (2)`–`(4)`), generalized-Laguerre radial oscillator eigenfunctions (`Eq. (9)`), boundary asymptotics (`Eq. (6)`), square-integrability, symmetric bosonic/fermionic and twisted superpositions (`Eq. (7)`), maximally asymmetric 1D potential (`Eq. (10)`–`(11)`, `Figures 1–2`), `Lemma 1` (`lemma_one_unfolding_and_chamber_support`), `Theorem 2` (`theorem_two_twoBody_asymmetric_hamiltonian`), and the Appendix Ishkhanyan–Krainov relativistic Dirac reduction potential and CES match (`Eq. (23)`–`(24)`, `ishkhanyanKrainovPotential`, `ishkhanyan_krainov_ces_match`).
- [Papers/arxiv_2312_13667/ThreeBodyJacobi.lean](Papers/arxiv_2312_13667/ThreeBodyJacobi.lean): Section 3.1 (`A = 3` Jacobi transformation `Eq. (13)`, potential and Laplacian separation `Eq. (14)`), formalization note counterexample `literal_eq14_mismatch_counterexample`, and equivalence between the six open Weyl chambers, the six `(X, Y)` wedges (`Figure 3`), and the six polar-angle sectors (`Figure 4`).
- [Papers/arxiv_2312_13667/ThreeBodyPolar.lean](Papers/arxiv_2312_13667/ThreeBodyPolar.lean): Section 3.2 (polar coordinate potential simplification, angular Pöschl–Teller operator `Eq. (15)` via Gegenbauer polynomials, exact 3-body bound-state energy formula `Eq. (16)` and radial Laguerre eigenvalue equation, and smooth local polar chart/Laplacian).
- [Papers/arxiv_2312_13667/ThreeBody.lean](Papers/arxiv_2312_13667/ThreeBody.lean): Sections 3.3–3.5 (single-chamber 3-body eigenfunctions `Eq. (17)`, positivity of ground states, six-fold linear independence, `Eq. (18)` formalization note counterexamples and repair, `Remark 3` `remark_three_wall_couplings_break_angular_reduction`, `Theorem 4` `theorem_four_threeBody_asymmetric_solvable`, complete unfolding `threeBody_complete_unfolding`, and bipartite parity 2-coloring `threeBody_bipartite_coloring_asymmetric`).
- [Papers/arxiv_2312_13667/ManyBodyAlgebra.lean](Papers/arxiv_2312_13667/ManyBodyAlgebra.lean): Section 4.1 algebraic and analytic infrastructure for arbitrary `A ≥ 2` (translation-invariant relative norm `relSqNorm`, three-term partial-fraction and inverse-difference identities, chamber Vandermonde products `chamberVandermonde`, Jastrow–Gaussian ground states `jastrowGaussianGroundState`, and Laguerre radial excited states `manyBodyRadialEigenfun`).
- [Papers/arxiv_2312_13667/ManyBody.lean](Papers/arxiv_2312_13667/ManyBody.lean): Section 4.1 main theorems (`calogeroOperatorApply_jastrowGaussianGroundState`, `calogeroOperatorApply_manyBodyRadialEigenfun`), universal bipartite parity 2-coloring (`parityChamberColoring_flips_across_wall`), and:
  - `Theorem 5` (`theorem_five_manyBody_asymmetric_solvable`, `Eq. (21)`–`(22)`).
  - `Theorem 6` (`theorem_six_inner_boundary_uniformity`).
- [Papers/arxiv_2312_13667/FourBodyCartography.lean](Papers/arxiv_2312_13667/FourBodyCartography.lean): Sections 4.2–4.3 and Figures 5–9 (`A = 4`). Orthonormal relative coordinates `(u_0, u_1, u_2) ∈ ℝ^3`, identification of the 6 collision planes, 24-triangle cube bijection `cubeTriangleToPerm` (`Figures 5, 7`), `Lemma 7` (`lemma_seven_geometric_uniqueness`, `lemma_seven_unique_cube_allocation`), uniqueness of the all-barriers-asymmetric 2-coloring (`unique_two_coloring_four`, `Figure 6`), shortened 3-digit and 2-digit tetrahedral notations (`Figures 8–9`), and the `12 + 12 + 12 = 36` singular boundary lengths `α = 1/√3`, `β = 1/2`, `γ = 1/√12` (`card_tetSingularWalls`, `wallPair4_tet_shared_segment`).

## Claim-to-Declaration Correspondence

| Paper Reference | Formalized Declaration(s) |
|:--- |:--- |
| `Eq. (1)`, `Eq. (5)` | `symmetricCalogeroPotential`, `calogeroOperatorApply`, `calogeroCoupling`, `angularParam` |
| `Eq. (2)`–`(4)`, `(6)`, `(7)`, `(9)` | `jacobiTwo`, `radialCalogeroOp1D_radialOscillatorEigenfun`, `tendsto_radialOscillatorEigenfun_div_rpow`, `bosonic_fermionic_eigenfunctions`, `twistedSuperposition_eigenfun` |
| `Eq. (8)`–`(11)`, `Figures 1–2` | `asymCalogeroPotential1D`, `maximalAsymPotential1D`, `leftSubspectrum`, `rightSubspectrum` |
| `Lemma 1` | `lemma_one_unfolding_and_chamber_support` |
| `Theorem 2` (`Eq. (12)`) | `theorem_two_twoBody_asymmetric_hamiltonian` |
| `Eq. (13)`–`(14)`, `Figures 3–4` | `jacobiThree`, `reducedThreeBodyPotential`, `symmetricCalogeroPotential_three_eq_reduced`, `literal_eq14_mismatch_counterexample`, `mem_openWeylChamber_perm123_iff`–`polar_sector_five_mem_wedge312` |
| `Eq. (15)`–`(17)` | `reducedThreeBodyPotential_polar`, `angularCalogeroOp3_angularEigenfun3`, `radialCalogero3_eigen_eq`, `calogeroOperatorApply_threeBodyChamberEigenfun`, `linearIndependent_threeBodyChamberEigenfun` |
| `Remark 3` (`Eq. (18)`) | `threeWallPotential`, `literalPrintedThreeWallPotential`, `literal_eq18_mismatch_counterexample`, `remark_three_wall_couplings_break_angular_reduction` |
| `Theorem 4` (`Eq. (19)`–`(20)`) | `theorem_four_threeBody_asymmetric_solvable`, `threeBody_complete_unfolding`, `threeBody_bipartite_coloring_asymmetric` |
| `Theorem 5` (`Eq. (21)`–`(22)`) | `theorem_five_manyBody_asymmetric_solvable` |
| `Theorem 6` | `HasUniformInnerWallCoupling`, `theorem_six_inner_boundary_uniformity`, `parityChamberColoring_flips_across_wall` |
| `Lemma 7`, `Figures 5–9` | `cubeTriangleToPerm`, `lemma_seven_geometric_uniqueness`, `lemma_seven_unique_cube_allocation`, `unique_two_coloring_four`, `card_tetSingularWalls`, `wallPair4_tet_shared_segment` |
| `Appendix`, `Eq. (23)`–`(24)` | `ishkhanyanKrainovPotential`, `ishkhanyanKrainovPotential_barrier_signs`, `ishkhanyan_krainov_ces_match` |
