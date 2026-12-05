# A Tropical Geometric Approach To Exceptional Points (`arXiv:2301.13485v1`)

## Formalization Notes

The notes below record mathematical discrepancies identified in the compiled preprint *A Tropical Geometric Approach To Exceptional Points* (`arXiv:2301.13485v1`, `main.tex`), together with the corresponding counterexample and amended theorems proved in `Papers/arxiv_2301_13485/SSHModel.lean` and `Papers/arxiv_2301_13485/HatanoNelsonDisorder.lean` under standard Lean axioms.

### 1. Non-Hermitian SSH Specialization at `t₁ = γ` and Odd-`N` Exponent Floor (`main.tex`, lines 171 and 228–245, Eq. (8), Fig. 3c, 3e)

- **Source statement (`arXiv:2301.13485v1`, `main.tex` lines 171, 228–234, and 243–245)**:
  For the `N × N` corner-perturbed non-Hermitian Su–Schrieffer–Heeger (SSH) matrix `H_SSH(ε)` in Eq. (7) (`main.tex` lines 213–224), which introduces non-reciprocity `γ` only in the intra-cell hopping `(t₁ - γ, t₁ + γ)` while keeping the inter-cell hopping `t₂` reciprocal, Eq. (8) writes the `ε¹` term of `p(ε, λ)` as `-t₂^{(N - 2) / 2} (t₁ + γ)^{N / 2} ε`, and lines 243–245 (with Fig. 3c, 3e at `N = 5, t₁ = 1, t₂ = 1, γ = 1`) state that at `t₁ = γ` (and `t₂ → 0`, or at `t₁ = γ` in line 245 and Fig. 3c, 3e) all coefficients of `p(ε, λ)` vanish other than the `ε¹` and `λ^N` terms, collapsing the Newton polygon and amoeba to a single line of slope `1 / N` and producing an `N`-th order exceptional point (`λ = ε^{1 / N}`).

- **Mathematical analysis**:
  1. For arbitrary `N ≥ 2`, the unique subdiagonal cycle contributing the `ε¹` term in `det(λ I - H_SSH(ε))` traverses `⌊(N - 1) / 2⌋` inter-cell bonds of weight `t₂` and `⌊N / 2⌋` intra-cell bonds of weight `t₁ + γ`, giving `-t₂^{(N - 1) / 2} (t₁ + γ)^{N / 2} ε` (`Papers.arxiv_2301_13485.charpoly_sshHamiltonian`). This agrees with `-t₂^{(N - 2) / 2} (t₁ + γ)^{N / 2} ε` for even `N = 2k`, whereas for odd `N = 2k + 1` (such as `N = 5` in Fig. 3) the algebraic exponents are `k = (N - 1) / 2` and `k = ⌊N / 2⌋` rather than half-integers `(2k - 1) / 2` and `(2k + 1) / 2`.
  2. When inter-cell hopping `t₂` is reciprocal (`γ₂ = 0`), setting `t₁ = γ` makes `H_SSH(0)` block lower-triangular with `⌊(N - 1) / 2⌋` decoupled `2 × 2` inter-cell blocks `[[0, t₂], [t₂, 0]]`, so `det(λ I - H_SSH(0)) = λ^{N - 2⌊(N - 1) / 2⌋} (λ^2 - t₂^2)^{⌊(N - 1) / 2⌋}` (`Papers.arxiv_2301_13485.charpoly_sshOpenMatrix_at_intra_ep`). In particular, for the `N = 5` parameter choice `t₁ = 1, t₂ = 1, γ = 1` of Fig. 3, `p(ε, λ) = λ^5 - 2 λ^3 + λ - 4 ε` retains nonzero `λ^3` and `λ^1` coefficients (`-2` and `1`), its tropicalization is `min(1, ω, 3ω, 5ω)` rather than `min(1, 5ω)`, `ω₀ = 1 / 5` is not a tropical root, and the exceptional point order is `1` rather than `5`. Conversely, setting `t₂ = 0` for any `N ≥ 3` also annihilates the `ε¹` term `-t₂^{(N - 1) / 2} (t₁ + γ)^{N / 2} ε`, leaving `p(ε, λ) = λ^N` (`Papers.arxiv_2301_13485.charpoly_sshHamiltonian_at_intra_ep_t2_zero`).

- **Counterexample and adjusted formulation in Lean**:
  - **Counterexample**: `Papers.arxiv_2301_13485.sshHamiltonian_five_at_ep_counterexample` and `Papers.arxiv_2301_13485.charpoly_sshHamiltonian_at_intra_ep_t2_zero` in `Papers/arxiv_2301_13485/SSHModel.lean`.
  - **Formalization**: Extending Eq. (7) to the general non-reciprocal SSH chain `nonReciprocalSSHHamiltonian N t₁ t₂ γ₁ γ₂` (whose `γ₂ = 0` specialization recovers `sshHamiltonian N t₁ t₂ γ₁`), unidirectional intra- and inter-cell hopping `t₁ = γ₁ ≠ 0` and `t₂ = γ₂ ≠ 0` eliminates every intermediate `λ^M` term (`1 ≤ M < N`), yielding `p(ε, λ) = λ^N - (2γ₂)^{(N - 1) / 2} (2γ₁)^{N / 2} ε`, tropicalization `min(1, Nω)`, unique tropical root `1 / N`, exceptional point order `N`, collapse of the Newton polygon to the segment between `(1, 0)` and `(0, N)` with amoeba tentacle rays `±(N, 1)`, and a one-dimensional open-boundary kernel localized on the right edge (`charpoly_nonReciprocalSSHHamiltonian_at_ep`, `puiseuxTropicalEval_nonReciprocalSSH_at_ep`, `exceptionalPointOrder_nonReciprocalSSH_at_ep`, `newtonPolytope_and_tentacles_nonReciprocalSSH_at_ep`, and `nhse_edge_collapse_nonReciprocalSSH_at_ep` in `Papers/arxiv_2301_13485/SSHModel.lean`).

### 2. Odd-`N` SSH Tropicalization Linear Coefficient Condition (`main.tex`, lines 236–243, Eq. (9))

- **Source statement (`arXiv:2301.13485v1`, `main.tex` lines 236–243, Eq. (9))**:
  Eq. (9) writes `trop(p(ε, λ))(ω) = min{m, ..., (N - 2)ω, Nω}` with `m = 1` for odd `N`, implicitly assuming the `λ¹` coefficient of the open-chain characteristic polynomial `p_open(λ)` does not vanish.

- **Mathematical analysis**:
  For `N = 2k + 1` (`k ≥ 1`), when `t₂ ≠ 0` and `t₁ + γ ≠ 0`, `min{1, ω, ..., (2k + 1)ω} = min(1, min(ω, (2k + 1)ω))` holds if and only if `(sshOpenMatrix (2k + 1) t₁ t₂ γ).charpoly.coeff 1 ≠ 0` (`Papers.arxiv_2301_13485.puiseuxTropicalEval_sshHamiltonian_odd`). At `N = 3, t₁ = 1, t₂ = 1, γ = √2`, `t₁ + γ ≠ 0` holds, yet the open-chain linear coefficient `t₁² - γ² + t₂² = 0` vanishes, yielding `p(ε, λ) = λ³ - (1 + √2)ε`, `trop(p)(ω) = min(1, 3ω)`, tropical root `1 / 3`, and exceptional point order `3` instead of `1`.

- **Counterexample and adjusted formulation in Lean**:
  - **Counterexample**: `Papers.arxiv_2301_13485.sshHamiltonian_three_missing_linear_term_counterexample` in `Papers/arxiv_2301_13485/SSHModel.lean`.
  - **Formalization**: `Papers.arxiv_2301_13485.puiseuxTropicalEval_sshHamiltonian_odd` proves `trop(p)(ω) = min 1 (min ω ((2k + 1) * ω))` and `exceptionalPointOrder = 1` under the exact hypothesis `(sshOpenMatrix (2k + 1) t₁ t₂ γ).charpoly.coeff 1 ≠ 0` (alongside `t₂ ≠ 0` and `t₁ + γ ≠ 0`), while `Papers.arxiv_2301_13485.puiseuxTropicalEval_sshHamiltonian_even` establishes the even-`N` case (`trop(p)(ω) = min 0 (2k * ω)` and `IsDegeneratePoint`) under `γ² ≠ t₁²`.

### 3. Arbitrary Real Scaling Disorder in the 4-Site Hatano–Nelson Model (`main.tex`, lines 262–280, Eqs. (11)–(12))

- **Source statement (`arXiv:2301.13485v1`, `main.tex` lines 262–280, Eqs. (11)–(12))**:
  After defining `H_dis` with subdiagonal scaling parameters `(c, d, n)` and superdiagonal parameters `(a, b, m)` (`main.tex` lines 265–271, where Eq. (11) writes the `(3, 2)` factor as `d` while line 273 lists `a, b, c, m, n`), line 273 describes the disorder parameters as *"arbitrary real numbers"* and lines 275–280 assert Eq. (12) `trop(p(r, λ))(ω) = min(4ω, 2ω + 1, ω + 1, 1)` whenever `cos θ, sin θ, cos φ, sin φ ≠ 0`, concluding that the disordered Hamiltonians are homotopically connected with invariant tropicalization.

- **Mathematical analysis**:
  In `det(λ I - H_dis)`, the constant and linear terms in `λ` carry the product `c d n` of the three subdiagonal couplings `2 c, 2 d, 2 n` at `r = 0`. If any of `c, d, n` vanishes—for instance `(a, b, c, d, m, n) = (1, 1, 0, 1, 1, 1)` at `θ = φ = π / 4` (so `cos θ, sin θ, cos φ, sin φ ≠ 0`)—then the `λ⁰` and `λ¹` terms vanish identically, leaving `trop(p)(ω) = min(4ω, 2ω + 1)` and exceptional point order `2` instead of `4`. Furthermore, along a straight-line homotopy `s ∈ [0, 1]` from `H_4` (`s = 0`) to `H_dis` (`s = 1`), any negative parameter `c = -1` (or `d < 0`, `n < 0`) crosses `(1 - s) + s(-1) = 0` at `s = 1 / 2`, dropping the exceptional point order from `4` to `2`.

- **Counterexample and adjusted formulation in Lean**:
  - **Counterexample**: `Papers.arxiv_2301_13485.disorderedHatanoNelson_zero_disorder_counterexample` in `Papers/arxiv_2301_13485/HatanoNelsonDisorder.lean`.
  - **Formalization**: `Papers.arxiv_2301_13485.tropicalEval_disorderedHatanoNelson_eq` and `Papers.arxiv_2301_13485.exceptionalPointOrder_disorderedHatanoNelson_generic` establish Eq. (12) and universal EP-4 under the sharp condition `c ≠ 0, d ≠ 0, n ≠ 0` (together with `cos θ ≠ 0, sin φ ≠ 0`); `hatanoNelsonDisorderHomotopy_universality` establishes straight-line homotopy invariance across `s ∈ [0, 1]` under `0 < c, d, n`; and the directional sections `disorderedHatanoNelson_theta_*` impose only their sharp non-vanishing hypotheses.

## Source & Attribution

- **Title**: *A Tropical Geometric Approach To Exceptional Points*
- **Author(s)**: Ayan Banerjee, Rimika Jaiswal, Madhusudan Manjunath, Awadhesh Narayan
- **Copyright**: Copyright © 2023 Ayan Banerjee, Rimika Jaiswal, Madhusudan Manjunath, Awadhesh Narayan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2301.13485 (`arXiv:2301.13485v1`); DOI: https://doi.org/10.1073/pnas.2302572120; PNAS, 120 (25) e2302572120 (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, constructions, propositions, model analyses, and Methods dualities in `arXiv:2301.13485v1` are formalized inside `namespace Papers.arxiv_2301_13485` and proved strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorems and zero open-conjecture hypotheses. Numerical raster plots of empirical complex amoeba interiors and Riemann-surface color maps in Figures 1–4 are represented mathematically through their exact tropical polynomials, Newton polygons, carrier sets, outer-normal tentacle recession cones, and analytic fractional-power holonomy branches wired to the evaluated Hamiltonian characteristic polynomials. Three source discrepancies—the SSH specialization at `t₁ = γ` with reciprocal inter-cell hopping, the odd-`N` SSH linear-coefficient condition in Eq. (9), and the non-vanishing/positivity conditions on real Hatano–Nelson scaling disorder in Eqs. (11)–(12)—are documented in `## Formalization Notes`, accompanied by compiling counterexamples and adjusted formulations in `Papers/arxiv_2301_13485/SSHModel.lean` and `Papers/arxiv_2301_13485/HatanoNelsonDisorder.lean`.

## Canonical Shared Foundations

The paper modules build on canonical upstream types and two reusable tropical-geometry leaf modules in `PaperLib`:

- **Puiseux series and valuation**: `TauCeti.puiseuxField ℂ` and `TauCeti.puiseuxField.addVal ℂ` (`TauCeti.RingTheory.LaurentSeries.Puiseux.{Basic,Valuation,AlgClosure}`).
- **Min-plus tropical semiring & univariate Puiseux tropicalization**: `MinTropical (WithTop ℝ)` (`PaperLib.Algebra.Tropical.Semiring`), `Polynomial.tropicalEval`, `Polynomial.IsTropicalRoot`, `Polynomial.tropicalRootFinset`, `Polynomial.rootValuationFinset`, and the Newton–Puiseux tropical valuation theorem `Polynomial.isTropicalRoot_puiseux_iff_exists_isRoot` (`PaperLib.Algebra.Tropical.PuiseuxRoot`).
- **Newton polygons & bivariate amoeba tentacles**: `MvPolynomial.newtonPolytope` (`PaperLib.Algebra.Tropical.NewtonPolytope`), `Complex.amoeba` (`PaperLib.Algebra.Tropical.Amoeba`), `MvPolynomial.polyZeroLocus`, `Complex.recessionDir`, `MvPolynomial.IsEdgeOuterNormal`, and `MvPolynomial.recessionDir_polyZeroLocus_eq_edgeOuterNormals` (`PaperLib.Algebra.Tropical.AmoebaTentacles`).

## Module Map

- `Papers/arxiv_2301_13485.lean` — Top-level umbrella re-exporting all modules of the formalization.
- `Papers/arxiv_2301_13485/Defs.lean` — Min-plus tropical semiring identities, valuation-preserving embedding `polyToPuiseux : ℂ[X] →+* TauCeti.puiseuxField ℂ`, matrix characteristic polynomial lifts `puiseuxCharpoly` and `mvCharpoly`, and definitions of nontrivial Puiseux roots (`IsNontrivialPuiseuxRoot`, `HasNontrivialPuiseuxRoot`), degenerate points (`IsDegeneratePoint`), and exceptional point order (`exceptionalPointOrder`).
- `Papers/arxiv_2301_13485/TropicalCharacterization.lean` — Real tropicalization `puiseuxTropicalEval`, bend-locus non-differentiability equivalence `isPuiseuxTropicalRoot_iff_not_differentiableAt`, tropical characterization of exceptional point order and degenerate points (`exceptionalPointOrder_eq_max_tropicalRoot_den`, `isDegeneratePoint_of_no_nonzero_tropicalRoot`, `matrix_exceptionalPointOrder_dichotomy`), amoeba tentacle outer-normal duality (`amoeba_tentacleDirections_eq_newtonPolygon_outerNormals`), Newton carrier sets (`newtonCarrierSet`), and univariate non-archimedean amoeba duality (`nonArchimedeanAmoeba_univariate_eq_tropicalRoots`).
- `Papers/arxiv_2301_13485/GainLossModels.lean` — Two-site dimer (`twoSiteHamiltonian`) and three-site trimer (`threeSiteHamiltonian`, `threeSiteAtBalanced`) gain-and-loss models: second-order exceptional point and Jordan block eigenvector coalescence at `γ = κ ≠ 0`, off-EP degenerate-point contrast (`γ^2 ≠ κ^2`), transition between EP-2 (`φ = -π / 4`) and EP-3 (`tan φ ≠ -1`, including `φ = -π / 6` and `φ = π / 4`), and strict interior lattice point `(1, 1)` of the Newton polygon at `φ = -π / 6`.
- `Papers/arxiv_2301_13485/SSHModel.lean` — Open-boundary and corner-perturbed `N`-site non-Hermitian SSH Hamiltonians (`sshOpenMatrix`, `sshHamiltonian`, `nonReciprocalSSHHamiltonian`): exact `ε`-linear characteristic polynomial expansion for `N ≥ 2`, even/odd parity constant-term valuations `m = 0` and `m = 1`, general even-`N` (`puiseuxTropicalEval_sshHamiltonian_even`) and odd-`N` (`puiseuxTropicalEval_sshHamiltonian_odd`) tropicalizations plus `N = 3` and `N = 5` counterexamples, and general-`N` unidirectional non-reciprocal EP-`N`, Newton/amoeba straight-line collapse, and 1D right-edge non-Hermitian skin-effect (NHSE) kernel.
- `Papers/arxiv_2301_13485/HatanoNelsonDisorder.lean` — Four-site corner-perturbed Hatano–Nelson and scaling-disordered Hamiltonians (`hatanoNelson4`, `disorderedHatanoNelson`): companion-matrix decomposition, universal tropicalization `min(4ω, 2ω + 1, ω + 1, 1)` (`= min(4ω, 1)`, EP-4), straight-line disorder homotopy invariance and `c = 0 / -1` counterexample (`disorderedHatanoNelson_zero_disorder_counterexample`), anisotropic EP-4 / EP-2 / EP-3 sections at `(0, π / 4)`, `(0, 0)`, and `(π / 4, 0)`, and cyclic order-`N` Riemann-sheet eigenmode holonomy (`epHolonomyBranch`, `epHolonomyPerm`) connected directly to `disorderedHatanoNelsonAtLoop` (`disorderedHatanoNelson_ep4_loop_holonomy`, `disorderedHatanoNelson_ep3_loop_holonomy`).
