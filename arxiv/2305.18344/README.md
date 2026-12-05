# Formalization of `arXiv:2305.18344v1` ("The Dirac equation on metrics of Eguchi-Hanson type")

Lean 4 (`v4.36.0`, `module` system) formalization of Zhuohua Cai and Xiao Zhang, *The Dirac
equation on metrics of Eguchi-Hanson type*.

## Formalization Notes

The notes below record mathematical statement discrepancies observed while formalizing Zhuohua Cai and
Xiao Zhang, *The Dirac equation on metrics of Eguchi-Hanson type* (`arXiv:2305.18344v1`,
`main.tex`). All counterexamples below satisfy every standing
assumption of Theorem 4.1 (`d > 2`, `B > 0`, `m, n ∈ ℤ`, `C : Fin 4 → ℂ`) and are formally
verified in [`Papers/arxiv-2305.18344/Singularities.lean`](Papers/arxiv_2305_18344/Singularities.lean) under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Proposition 4.1 (`main.tex` lines 531–544): Omitted Nonvanishing Conditions on `Cᵢ`

#### Source statement

In Theorem 4.1 (`main.tex` lines 398–409), the constants `C₁, C₂, C₃, C₄ ∈ ℂ` (indexed
as `C 0, C 1, C 2, C 3` in Lean) are arbitrary complex constants. Immediately afterward, Proposition
4.1 (`main.tex` lines 531–544) states without qualification:

- *"The harmonic spinor `Φ`, constructed in Theorem 4.1, as well as its norm `|Φ|` are singular
  at `r = r₀`."*
- In each of the nine cases `(1)`–`(9)` partitioned by `a_{mn}^-` and `b_{mn}^-`, `|\Phi|` (together
  with the listed angular factors `vᵢ`) is singular along either the `x₁ x₂`-plane (`θ → 0⁺`) or
  the `x₃ x₀`-plane (`θ → π⁻`).

#### Why the unguarded statement fails

1. **Zero spinor (`C = 0`)**: Taking `C = 0` yields the identically zero harmonic spinor `Φ = 0`,
   whose norm `|Φ|` is everywhere `0` and blows up neither as `r → r₀⁺` nor as `θ → 0⁺` or
   `θ → π⁻`.
2. **Nowhere-vanishing spinors lacking radial blowup at `r = r₀`**: The radial exponents of
   `r - r₀` in `u₁, u₂, u₃, u₄` satisfy (`main.tex` lines 555–560):
   - for `m ≤ -1`: `a_m^- > 0` and `-1/2 - a_m^+ > 0` (so `u₁(r) → 0` and `u₄(r) → 0` as
     `r → r₀⁺`), while `a_m^+ < 0` and `-1/2 - a_m^- < 0` (only `u₂, u₃` blow up);
   - for `m ≥ 1`: `a_m^+ > 0` and `-1/2 - a_m^- > 0` (so `u₂(r) → 0` and `u₃(r) → 0` as
     `r → r₀⁺`), while `a_m^- < 0` and `-1/2 - a_m^+ < 0` (only `u₁, u₄` blow up).
   Thus, whenever `m ≤ -1` and `C 1 = C 2 = 0` (with `C 0 ≠ 0` or `C 3 ≠ 0`), or whenever `m ≥ 1`
   and `C 0 = C 3 = 0` (with `C 1 ≠ 0` or `C 2 ≠ 0`), `Φ` is nowhere vanishing everywhere on the
   coordinate manifold, yet `|Φ(r, θ)| → 0` as `r → r₀⁺`.
3. **Nowhere-vanishing spinors lacking angular norm blowup on both planes**: In case `(6)`
   (`0 ≤ a_{mn}^-`, `b_{mn}^- ≤ -d/2`), the singular angular functions along both the `x₁ x₂`-plane
   and the `x₃ x₀`-plane are `(v₂, v₄)` (`C 1, C 3`), while `(v₁, v₃)` remain finite on both
   planes. Choosing `C = ![1, 0, 0, 0]` (`C 1 = C 3 = 0`) gives a nowhere-vanishing harmonic spinor
   whose norm `|Φ(r, θ)|` has finite limits along both `θ → 0⁺` and `θ → π⁻`. Symmetrically, in
   case `(8)` (`a_{mn}^- ≤ -d/2`, `0 ≤ b_{mn}^-`), only `(v₁, v₃)` (`C 0, C 2`) blow up on the
   two planes, so `C = ![0, 1, 0, 0]` (`C 0 = C 2 = 0`) is nowhere vanishing while `|Φ(r, θ)|`
   has finite limits along both `θ → 0⁺` and `θ → π⁻`. (Notice also that the phrasing *"either at
   `x₁ x₂`-plane or at `x₃ x₀`-plane"* corresponds to examining the two coordinate limits `θ → 0⁺`
   and `θ → π⁻` separately; when the active coefficients are nonzero, blowup actually holds along
   both planes simultaneously, which immediately implies the stated disjunction.)

#### Verified Lean counterexamples (`Singularities.lean`)

- `prop4_1_counterexample_zero`: `(d, B, m, n, C) = (3, 1, 0, 0, 0)` gives a Theorem 4.1 harmonic
  spinor with `spinorNorm (Φ x) = 0` everywhere, `¬ SingRadial ...`, and no blowup as `θ → 0⁺`
  or `θ → π⁻`.
- `prop4_1_counterexample_radial_le_neg_one`: `(d, B, m, n, C) = (3, 1, -1, 0, ![1, 0, 0, 0])`
  is a nowhere-vanishing harmonic spinor (`∀ x, Φ x ≠ 0`) satisfying
  `Tendsto (fun r ↦ harmonicSpinorNormSlice 3 1 (-1) 0 C r θ) (𝓝[>] r₀) (𝓝 0)` and
  `¬ SingRadial ...` (both on `(r, θ)` slices and along manifold radial rays in
  `WithMetric (lebrunZhangMetric ...)`).
- `prop4_1_counterexample_radial_one_le`: `(d, B, m, n, C) = (3, 1, 1, 0, ![0, 1, 0, 0])` is a
  nowhere-vanishing harmonic spinor with `|Φ(r, θ)| → 0` as `r → r₀⁺` and `¬ SingRadial ...`.
- `prop4_1_counterexample_case6`: `(d, B, m, n, C) = (3, 1, -1, 0, ![1, 0, 0, 0])` satisfies the
  case `(6)` inequalities `0 ≤ a_{mn}^-` and `b_{mn}^- ≤ -3/2` and is nowhere vanishing, yet `|Φ|`
  has finite limits as `θ → 0⁺` and `θ → π⁻`, proving
  `¬ (SingX12Even ... ∨ SingX30Even ...)`.
- `prop4_1_counterexample_case8`: `(d, B, m, n, C) = (3, 1, 1, 0, ![0, 1, 0, 0])` satisfies the
  case `(8)` inequalities `a_{mn}^- ≤ -3/2` and `0 ≤ b_{mn}^-` and is nowhere vanishing, yet `|Φ|`
  has finite limits as `θ → 0⁺` and `θ → π⁻`, proving
  `¬ (SingX12Odd ... ∨ SingX30Odd ...)`.

#### Amended theorems (`Singularities.lean`)

- **Sharp radial singularity**: `harmonicSpinorNormSlice_radial_tendsto_atTop` and
  `harmonicSpinorAnsatz_radial_tendsto_atTop` prove radial blowup `|Φ| → +∞` as `r → r₀⁺` under
  the exact active-component hypothesis
  `(m = 0 ∧ C ≠ 0) ∨ (m ≤ -1 ∧ (C 1 ≠ 0 ∨ C 2 ≠ 0)) ∨ (1 ≤ m ∧ (C 0 ≠ 0 ∨ C 3 ≠ 0))`, and
  `harmonicSpinorNormSlice_radial_tendsto_zero_of_le_neg_one` /
  `harmonicSpinorNormSlice_radial_tendsto_zero_of_one_le` prove the complementary `|Φ| → 0`
  vanishing behavior when those active coefficients vanish.
- **Sharp per-case angular singularities (`∧`-form)**: `prop4_1_case1` through `prop4_1_case9`
  prove the exact conjunctive singularity statements on both coordinate planes under the minimal
  active coefficient hypotheses (`C ≠ 0`, `C 0 ≠ 0 ∨ C 2 ≠ 0`, `C 1 ≠ 0 ∨ C 3 ≠ 0`).
- **Uniform Proposition 4.1 (`∨`-form)**: `proposition_4_1` establishes both `SingRadial` and all
  nine disjunctive claims `(1)`–`(9)` under `∀ i : Fin 4, C i ≠ 0`, and
  `prop4_1_witness_case1` through `prop4_1_witness_case9` give explicit `(d, B) = (3, 1)`
  inhabitants simultaneously realizing every case `(1)`–`(9)`.

## Source & Attribution

- **Title**: *The Dirac equation on metrics of Eguchi-Hanson type*
- **Author(s)**: Zhuohua Cai, Xiao Zhang
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2305.18344 (`arXiv:2305.18344v1`); DOI: https://doi.org/10.1088/1572-9494/acc7f3; Commun. Theor. Phys. 75 (2023) 055002 (5pp)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Domain scope**: All differential-geometric, curvature, spin-connection, parallel-spinor, Dirac,
  and harmonic-spinor statements are formalized on the regular open Euler-coordinate manifold
  `coordDomain r₀ = {(r, θ, φ, ψ) ∈ ℝ⁴ | r > r₀, 0 < θ < π}` (via `TauCeti.WithMetric`), where
  the metric expression `(2.1)`, dual orthonormal frame `(2.3)`, and spin connection `(3.1)` are
  smooth and nondegenerate. Background topological remarks (`ℝ_{≥ 0} × P³`, `ℝ_{≥ 0} × S³ / ℤ_d`,
  global geodesic completeness across the bolt `r = r₀` and coordinate poles `θ ∈ {0, π}`, and
  the `d = 2` hypergeometric solutions cited from Sucu–Ünal) are narrative context not formalized
  as global orbifold/quotient manifolds.
- **Intermediate display typo (`main.tex` line 348)**: In the proof of Theorem 3.1, cancelling
  `2 / r` from (3.4) produces `(f / 2) (i Φ₄, i Φ₃)^t` rather than the printed
  `(f / r) (i Φ₄, i Φ₃)^t`. Since `f(r) / 2` still depends non-trivially on `r` when `B > 0`,
  `Φ₃ = Φ₄ = 0` and Theorem 3.1 hold verbatim as proved in
  [`SpinConnection.lean`](Papers/arxiv_2305_18344/SpinConnection.lean).
- **Proposition 4.1 (`main.tex` lines 531–544)**: The source proposition omits nonvanishing
  hypotheses on the complex constants `Cᵢ` from Theorem 4.1 (`C = 0`, or active components
  vanishing while other components remain nonzero). See `## Formalization Notes` for five
  compiling counterexamples on genuine Theorem 4.1 harmonic spinors and the sharp amended theorems
  in [`Singularities.lean`](Papers/arxiv_2305_18344/Singularities.lean).

## Module Map

| Module | Summary |
|:--- |:--- |
| [`Papers/arxiv-2305.18344.lean`](Papers/arxiv_2305_18344/) | Umbrella module re-exporting all submodules |
| [`Metric.lean`](Papers/arxiv_2305_18344/Metric.lean) | Open domain `coordDomain`, Maurer–Cartan forms `σ₁, σ₂, σ₃`, orthonormal coframe/frame, `ehMetric`, `eguchiHansonMetric` (`(2.5)`), `lebrunZhangMetric` (`(2.6)`) |
| [`CliffordRep.lean`](Papers/arxiv_2305_18344/CliffordRep.lean) | `4 × 4` gamma matrices `gammaMat` ((3.2)), Clifford relations, skew-Hermiticity, `Cl(0, 4)` algebra hom, unitary `Spin(4)` representation `spinRep` |
| [`RadialAngularODE.lean`](Papers/arxiv_2305_18344/RadialAngularODE.lean) | Power indices `radExp*`/`angExp*`, explicit solutions `radU1`–`4` ((4.1)) & `angV1`–`4` ((4.2)), ODEs, asymptotic limits, `polarToCartesian` ((4.7)) |
| [`Connection.lean`](Papers/arxiv_2305_18344/Connection.lean) | Maurer–Cartan exterior derivatives, Cartan 1st structure equations `ehConnectionForm` ((2.4)), Koszul Levi-Civita connection identification |
| [`Curvature.lean`](Papers/arxiv_2305_18344/Curvature.lean) | Cartan 2nd structure equations, Riemann/Ricci/scalar curvature, Eguchi–Hanson Ricci-flatness/anti-self-duality/non-flatness, LeBrun–Zhang scalar-flatness & non-Ricci-flatness |
| [`SpinConnection.lean`](Papers/arxiv_2305_18344/SpinConnection.lean) | `spinCovariantDerivative` ((3.1)), component equations (3.3)–(3.6), Theorem 3.1 (`finrank = 2` parallel spinors on Eguchi–Hanson), LeBrun–Zhang nonexistence |
| [`HarmonicSpinors.lean`](Papers/arxiv_2305_18344/HarmonicSpinors.lean) | `diracOp`, coordinate reduction (4.3), separation of variables (4.4)–(4.6), Theorem 4.1 explicit harmonic spinors & nowhere-vanishing witness |
| [`Singularities.lean`](Papers/arxiv_2305_18344/Singularities.lean) | Sharp radial/angular blowup & vanishing, guarded Proposition 4.1 `(1)`–`(9)` (`∧` & `∨` forms), five disproofs, nine `(3, m, n)` joint witnesses |

## Main Source-to-Lean Correspondence

- **Section 2 — Metrics of Eguchi–Hanson Type (`main.tex` lines 157–224)**:
  - `ehMetric`, `ehCoord`, `ehFrame`, `orthonormal_ehFrame`, `ehFrame_coframeForm`
  - `eguchiHansonMetric`, `lebrunZhangMetric`
  - `mextDeriv_ehCoframeForm_eq_neg_sum`, `leviCivitaConnection_ehFrame_eq_sum`
  - `eguchiHanson_ricciTensor_eq_zero`, `eguchiHanson_curvatureForm_antiSelfDual`,
    `eguchiHanson_curvatureTensor_ne_zero`
  - `lebrunZhang_scalarCurvature_eq_zero`, `lebrunZhang_ricciTensor_ne_zero`
- **Section 3 — Spin Connection & Parallel Spinors (`main.tex` lines 226–388)**:
  - `gammaMat`, `cliffordAlgHom`, `spinRep`, `cliffordVector_spinVectorAction`
  - `spinCovariantDerivative`, `spinCovariantDerivative_ehFrame_0`–`3`
  - `isParallelSpinor_eguchiHanson_iff`, `finrank_parallelSpinorSubmodule`,
    `parallelSpinorDiffSubmodule_finrank` (Theorem 3.1)
  - `parallelSpinor_eq_zero_of_lebrunZhang`, `parallelSpinorSubmodule_lebrunZhang_eq_bot`
- **Section 4 — Harmonic Spinors & Singular Sets (`main.tex` lines 390–571)**:
  - `diracOp`, `IsHarmonicSpinor`, `diracOp_eq_zero_iff_DE1`
  - `diracOp_separatedSpinor_eq_zero_iff_SE`, `diracOp_separatedSpinor_eq_zero_iff_LR0`
  - `diracOp_harmonicSpinorAnsatz_eq_zero`, `isHarmonicSpinor_harmonicSpinorAnsatz`,
    `harmonicSpinorAnsatz_ne_zero`, `exists_nonzero_harmonicSpinor_lebrunZhang` (Theorem 4.1)
  - `harmonicSpinorNormSlice_radial_tendsto_atTop`, `harmonicSpinorAnsatz_radial_tendsto_atTop`,
    `polarToCartesian_tendsto_x1x2_plane`, `polarToCartesian_tendsto_x3x0_plane`,
    `prop4_1_case1`–`prop4_1_case9`, `proposition_4_1` (Proposition 4.1)
  - `prop4_1_counterexample_zero`, `prop4_1_counterexample_radial_le_neg_one`,
    `prop4_1_counterexample_radial_one_le`, `prop4_1_counterexample_case6`,
    `prop4_1_counterexample_case8`, `prop4_1_witness_case1`–`prop4_1_witness_case9`
