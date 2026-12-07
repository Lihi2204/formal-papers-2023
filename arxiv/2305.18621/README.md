# Geodesics on Metrics of Eguchi-Hanson Type (`arXiv:2305.18621v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Yekun Yang and Xiao Zhang, *"Geodesics on metrics of Eguchi-Hanson type"*
(`arXiv:2305.18621v1`, Eur. Phys. J. C (2023), DOI
[10.1140/epjc/s10052-023-11762-x](https://doi.org/10.1140/epjc/s10052-023-11762-x)).

## Source & Attribution

- **Title**: *Geodesics on metrics of Eguchi-Hanson type*
- **Author(s)**: Yekun Yang, Xiao Zhang
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain
  Dedication.
- **Source**: https://arxiv.org/abs/2305.18621 (`arXiv:2305.18621v1`); DOI:
  https://doi.org/10.1140/epjc/s10052-023-11762-x; arXiv gr-qc (2023)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication
  (https://creativecommons.org/publicdomain/zero/1.0/, legal code:
  https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of
  CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the
  source preprint. No endorsement by or affiliation with the original authors or copyright holders
  is implied.

## Scope

All definitions, lemmas, propositions, theorems, geodesic non-vacuity witnesses, and errata
counterexamples in this formalization are proved **under standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axiomatized theorems.

The formalization models the Eguchi-Hanson-type Riemannian manifold on the open four-dimensional
coordinate domain
$\{(r, \theta, \varphi, \psi) \in \mathbb{R}^4 : r > 0,\, 0 < \theta < \pi,\, f(r) > 0\}$
via `TauCeti.WithMetric`, smooth bilinear metric sections, the Levi-Civita connection, and
`TauCeti.Manifold.IsGeodesicCurveOn`. Approach to the removable singularity $r_0$, turning radius
$r_+$, or turning radius $\bar{r}_0$ is expressed rigorously by one-sided limits along the open
parameter interval $(a, b)$ at $t_1 \in [a, b]$. Coordinate-box predicates `IsInRicciFlatBox` and
`IsInScalarFlatBox` record the coordinate ranges in Section 2; global topological quotient glueing
across $r = r_0$ and $\theta \in \{0, \pi\}$ on $\mathbb{R}_{\ge 0} \times S^3 / \mathbb{Z}_n$ is
background narrative in Section 2 and is not constructed as a quotient manifold here. Several
minor typographic and missing-hypothesis discrepancies in the source preprint are repaired in the
theorem statements and documented with compiling counterexamples in [Formalization Notes](#formalization-notes).

## Module Map

- Reusable library dependency:
  - [`PaperLib.Analysis.SpecialFunctions.EllipticIntegralReduction`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/SpecialFunctions/EllipticIntegralReduction.lean) — trigonometric Vieta identities and incomplete cubic elliptic integral primitives (`ellipticCubicPrim1`, `ellipticCubicPrim2`, `ellipticCubicPrimPole`, `ellipticCubicPrimQuad`, `ellipticCubicPrimSqBilinear`) built on `TauCeti.Real.{legendreF, legendreE, legendrePi}`.
- Paper modules (`Papers.arxiv_2305_18621`):
  - [`Papers.arxiv_2305_18621`](Papers/arxiv_2305_18621/) — top-level umbrella re-exporting all modules of the formalization.
  - [`Metric.lean`](Papers/arxiv_2305_18621/Metric.lean) — Cartan-Maurer one-forms `σ₁, σ₂, σ₃`, exterior structural equations `dσ₁ = 2 σ₂ ∧ σ₃` (cyclic), potential functions `f`, quartic factorization, `EguchiHansonSpace`, `scalarFlatSpace`, `ricciFlatSpace`, and coordinate metric/inverse metric matrices.
  - [`Christoffel.lean`](Papers/arxiv_2305_18621/Christoffel.lean) — Levi-Civita Christoffel symbols matching the 14 nonvanishing Section 2 formulas, equivalence between `TauCeti.Manifold.IsGeodesicCurveOn` and `EguchiHansonGeodesicODE`, and local initial-value geodesic existence (`exists_eguchiHansonGeodesic_Ioo`).
  - [`Appendix.lean`](Papers/arxiv_2305_18621/Appendix.lean) — Appendix bridge to `TauCeti.Real.{legendreF, legendreE, legendrePi}` and repaired Propositions 5.1–5.4.
  - [`ScalarFlatRadial.lean`](Papers/arxiv_2305_18621/ScalarFlatRadial.lean) — Subsections 3.1–3.2: constant `(θ, φ, ψ)` (Theorem 3.1) and constant `(φ, ψ)` (Theorem 3.2).
  - [`ScalarFlatHopf.lean`](Papers/arxiv_2305_18621/ScalarFlatHopf.lean) — Subsection 3.3: constant `(θ, φ)` reduced ODEs, turning radius `r₊` (Lemma 3.1), general trajectory (Theorem 3.3.1), and trajectories passing through `r₀` (Theorem 3.3.2).
  - [`ScalarFlatRadialWitnesses.lean`](Papers/arxiv_2305_18621/ScalarFlatRadialWitnesses.lean) — non-vacuity geodesic witnesses on `scalarFlatSpace 2 1` for Theorems 3.1, 3.2, and 3.3.2.
  - [`ScalarFlatHopfWitnesses.lean`](Papers/arxiv_2305_18621/ScalarFlatHopfWitnesses.lean) — non-vacuity geodesic witness on `scalarFlatSpace 2 1` for Theorem 3.3.1.
  - [`ScalarFlatAngular.lean`](Papers/arxiv_2305_18621/ScalarFlatAngular.lean) — Subsections 3.4–3.6: constant `(θ, ψ)` dichotomy and trajectories (Theorem 3.4), repaired constant-`r` ODE reduction and rigidity classification (Theorem 3.5), and constant-`φ` dichotomy.
  - [`ScalarFlatWitnesses.lean`](Papers/arxiv_2305_18621/ScalarFlatWitnesses.lean) — non-vacuity geodesic witnesses on `scalarFlatSpace 2 1` for Theorem 3.4 and repaired Theorem 3.5.
  - [`RicciFlatGeodesics.lean`](Papers/arxiv_2305_18621/RicciFlatGeodesics.lean) — Section 4 opening reduced ODE system, global dichotomy, and Lemma 4.1 (`T(x)` monotonicity, bounds, and repaired equality characterization).
  - [`RicciFlatSolutions.lean`](Papers/arxiv_2305_18621/RicciFlatSolutions.lean) — Section 4 turning-point parameters, trigonometric cubic roots, Lemma 4.2 (`r̄₀ ≥ B^(1/4)` and equality characterization), and depressed cubic factorization.
  - [`RicciFlatFirstIntegrals.lean`](Papers/arxiv_2305_18621/RicciFlatFirstIntegrals.lean) — Section 4 conserved momenta, energy first integral, strict root ordering, and algebraic elliptic-primitive evaluations.
  - [`RicciFlatTrajectories.lean`](Papers/arxiv_2305_18621/RicciFlatTrajectories.lean) — Section 4 Theorem 4.1 (`r̄₀ > B^(1/4)` closed-form trajectories with repaired modulus, `Π`-prefactors, and equatorial case split).
  - [`RicciFlatThroughR0.lean`](Papers/arxiv_2305_18621/RicciFlatThroughR0.lean) — Section 4 Theorem 4.2 (closed-form trajectories passing through `B^(1/4)`).
  - [`RicciFlatWitnesses.lean`](Papers/arxiv_2305_18621/RicciFlatWitnesses.lean) — non-vacuity geodesic witnesses on `ricciFlatSpace 1` for Theorem 4.1 (non-equatorial `θ = π / 3`) and Theorem 4.2.
  - [`ErrataWitnesses.lean`](Papers/arxiv_2305_18621/ErrataWitnesses.lean) — compiling counterexamples for the statement discrepancies documented in [Formalization Notes](#formalization-notes).

## Formalization Notes

This file documents mathematical discrepancies and omitted hypotheses found while formalizing
`arXiv:2305.18621v1` (*Geodesics on metrics of Eguchi-Hanson type*, Yekun Yang and Xiao Zhang)
under standard Lean axioms. Every counterexample listed below is verified in Lean on genuine
canonical carriers in [`ErrataWitnesses.lean`](Papers/arxiv_2305_18621/ErrataWitnesses.lean), and the repaired theorem
statements appear in the corresponding paper modules.

### 1. Section 3.5 (`Eq44` and Theorem 3.5 `\ref{thm4}`): Omitted Hopf Term in Constant-`r` Equation

- **Source location (`arXiv:2305.18621v1`)**: `main.tex`, equation `(3.16)` / `\ref{Eq44}` (line
  510) and Theorem `\ref{thm4}` (lines 515–527).
- **Discrepancy**: Substituting constant `r = r_c > r_0` into the radial geodesic equation
  `\ref{eqa}` eliminates `r'` and `r''`, leaving
  `-(f / 4) (r sin²θ + ((r² f)' / 2) cos²θ) (φ')² - (f (r² f)' / 4) cos θ φ' ψ' - (f (r² f)' / 8) (ψ')² = 0`,
  which simplifies to
  `(r f / 4) (θ')² + (r f / 4) sin²θ (φ')² + (f (r² f)' / 8) (cos θ φ' + ψ')² = 0`.
  Equation `\ref{Eq44}` omits the third quadratic term `(f (r² f)' / 8) (cos θ φ' + ψ')²`
  (coming from `-(f (r² f)' / 8) (ψ')²` together with the `cos θ φ' ψ'` and `cos²θ (φ')²`
  Christoffel contributions). Because `(r² f)' = 2 r + 2 B / r³ > 0` and `f(r) > 0` for all
  `r > r_0`, the coefficient of `(cos θ φ' + ψ')²` is strictly positive, forcing `ψ' = 0` (`ψ₀ = 0`)
  alongside `θ' = φ' = 0` — so no nonconstant linear geodesic `ψ(t) = ψ₁ + ψ₀ t` with `ψ₀ ≠ 0`
  exists at constant radius. (Additionally, `main.tex:518-520` prints `\lim_{r → r_0}` in the
  boundary conditions although `r > r_0` is a constant radius, and `ψ(t) = ψ₁ + ψ₀ t` omits an
  initial-time shift when `t₁ ≠ 0`.)
- **Counterexample & repair**:
  `Papers.arxiv_2305_18621.erratum_sec3_5_linear_psi_not_geodesic` exhibits the curve
  `γ(t) = (2, π / 2, 0, t)` on `scalarFlatSpace 2 1` (`r_c = 2 > r_0 = 1`, `ψ₀ = 1`) and proves
  `¬ IsGeodesicCurveOn coordModel γ (Ioo (-1) 1)`. Repaired declarations in `ScalarFlatAngular.lean`:
  `scalarFlat_geodesicODE_const_r`, `scalarFlat_geodesic_const_r`,
  `scalarFlat_geodesic_const_r_of_tendsto`, and `isGeodesicCurveOn_const_scalarFlatSpace`.

### 2. Section 4 Theorem 4.1 (`\ref{thm6}`): Inverted Elliptic Modulus `k² > 1`

- **Source location (`arXiv:2305.18621v1`)**: `main.tex`, Theorem `\ref{thm6}`, line 650.
- **Discrepancy**: Theorem `\ref{thm6}` defines
  `k² = sin(η / 3 + π / 3) / sin(π / 3 - η / 3)`. From the trigonometric differences of the ordered
  cubic roots `u_4 < 0 < u_3 < u_2` with `η ∈ (0, π)`,
  `(u_3 - u_4) / (u_2 - u_4) = sin(π / 3 - η / 3) / sin(η / 3 + π / 3)`, which is the reciprocal.
  For every `η ∈ (0, π)`, the printed ratio satisfies `k² > 1`, violating the standing constraint
  `0 < k < 1` (`main.tex:240, 764`).
- **Counterexample & repair**:
  `Papers.arxiv_2305_18621.erratum_thm4_1_printed_modulus_gt_one` proves for all `η ∈ (0, π)`
  that `1 < sin(η / 3 + π / 3) / sin(π / 3 - η / 3)` while its reciprocal lies in `(0, 1)`. Repaired
  in `RicciFlatTrajectories.lean` (`ricciFlat_geodesic_const_theta`).

### 3. Section 4 Theorem 4.1 (`\ref{thm6}`): `Π`-Term Prefactors in `ψ(r)`

- **Source location (`arXiv:2305.18621v1`)**: `main.tex`, Theorem `\ref{thm6}`, lines 642 and 644.
- **Discrepancy**: Using the true modulus `k² = (u_3 - u_4) / (u_2 - u_4)`, substituting
  `u_2 - u_3 = (Q² / (2 r_1²)) sin(η / 3)` and `√(u_2 - u_4) = Q √(sin(η / 3 + π / 3)) / (√2 r_1)`
  into the Appendix Proposition 5.3 coefficient `(u_2 - u_3) / (√B √(u_2 - u_4))` and multiplying
  by `ε B^(3/2) φ_0 cos θ / (2 r_1)` yields `1 / (2 √2 r_1²)` on the `Π(h_1, α, k²)` and
  `Π(h_2, α, k²)` terms of `ψ(r)`, whereas lines 642 and 644 print `√2` (missing `1 / (4 r_1²)`).
- **Counterexample & repair**:
  `Papers.arxiv_2305_18621.erratum_thm4_1_psi_prefactor_discrepancy` verifies at
  `(B, r_1, φ_0, θ) = (1, 1, 3, π / 3)` that the `r_1 = 1` printed formula `erratumThm41PrintedPsi`
  has `√2 ≠ 1 / (2 √2 r_1²)` and its `u`-derivative at `u = r̄_0² + 1` disagrees with the ODE
  `\ref{106}` right-hand side. Repaired in `RicciFlatTrajectories.lean`
  (`ricciFlat_geodesic_const_theta`) and `RicciFlatFirstIntegrals.lean` (`ricciFlat_primQuad_eval`).

### 4. Section 4 Theorem 4.1 (`\ref{thm6}`): Equatorial Degeneracy `r_- = √B` at `θ = π / 2`

- **Source location (`arXiv:2305.18621v1`)**: `main.tex`, Theorem `\ref{thm6}`, lines 624,
  639–644, and 648.
- **Discrepancy**: Theorem `\ref{thm6}` is stated `"with only constant θ ∈ (0, π)"`, including
  `θ = π / 2`. When `θ = π / 2` and `r̄_0 > B^(1/4)`, the middle root satisfies `r_- = u_3 = √B`,
  so both `r_- - √B` and `r_-² - B` vanish in the denominators of `ψ(r)` while `cos(π / 2) = 0`.
  On the metric directly, equation `\ref{eqf1}` gives `ψ'(t) = 0` (`ψ(t) = ψ_1`) when `θ = π / 2`.
- **Counterexample & repair**:
  `Papers.arxiv_2305_18621.erratum_thm4_1_equatorial_r_minus_eq_sqrt_B` verifies at
  `(B, r_1, φ_0, θ) = (1, 1, 3, π / 2)` that `|φ_0| ≥ 2 |r_1| / B^(1/4)` and `r̄_0 = 3 / 2 > 1`
  hold while `r_- = √B = 1` and `r_-² - B = 0`. Repaired in `RicciFlatTrajectories.lean` by
  splitting on `θ₁ = π / 2` (`ψ = ψ₁`) versus `θ₁ ≠ π / 2` (`r_- < √B`).

### 5. Section 4 Lemma 4.1 (`\ref{T0-2}`): Misstated Equivalence `x = 1 ↔ θ = π / 2`

- **Source location (`arXiv:2305.18621v1`)**: `main.tex`, Lemma `\ref{T0-1}`, display `\ref{T0-2}`
  (line 569; similarly `η = 0 ↔ ...` on line 619).
- **Discrepancy**: Line 569 prints `-1 < T(x) ≤ 1, x = 1 \Llrw θ = π / 2`. Because `x ≥ 1` and
  `θ ∈ (0, π)` vary independently, `x = 1` does not imply `θ = π / 2` (nor conversely); the true
  condition is the equality characterization `T(x) = 1 ↔ x = 1 ∧ θ = π / 2`.
- **Counterexample & repair**: `Papers.arxiv_2305_18621.erratum_lem4_1_biconditional_false`
  evaluates `(x, θ) = (1, π / 3)` (`T(1) = 37 / 64 ≠ 1`). Repaired in `RicciFlatGeodesics.lean`
  (`ricciFlatAuxT_eq_one_iff`).

### 6. Theorems 3.2, 3.4, and 4.2: Missing Absolute Values on Angular Velocity

- **Source location (`arXiv:2305.18621v1`)**: `main.tex`, Theorem `\ref{thm3-2}` (line 301),
  Theorem `\ref{thm3-4}` (line 476), and Section 4 Theorem 4.2 (line 728).
- **Discrepancy**: The hypotheses `r_1 > r_0 θ_0 / 2`, `r_1 > r_0 φ_0 / 2`, and
  `r_1 > B^(1/4) φ_0 / 2` omit absolute values on `θ_0` and `φ_0`. For sufficiently negative
  `θ_0 < 0` or `φ_0 < 0`, the unguarded inequality holds even when `r_1² - r_0² θ_0² / 4 < 0`,
  `k² > 1`, or `r_1 ≤ 0`.
- **Counterexample & repair**:
  `Papers.arxiv_2305_18621.erratum_missing_abs_negative_velocity` verifies at
  `(n, B, r_1, θ_0) = (2, 1, 1, -4)` that `r_0 θ_0 / 2 = -2 < 1 = r_1`, yet `1 - 4 = -3 < 0`,
  `k² = 5 / 2 > 1`, and the energy equation admits no real radial velocity at `r = 3 / 2`. Repaired
  with `|θ_0|` and `|φ_0|` in `ScalarFlatRadial.lean`, `ScalarFlatAngular.lean`, and
  `RicciFlatThroughR0.lean`.

### 7. Sections 3.2, 3.3, and 4: Extraneous `ε` in Intermediate Angular-Momentum Equations

- **Source location (`arXiv:2305.18621v1`)**: `main.tex`, lines 328 (`dθ/dt`), 405 (`\ref{a1}`,
  `dψ/dt`), and 661 (`\ref{eqf2}`, `dφ/dt`).
- **Discrepancy**: Integrating `(d/dt) ln(r² |dθ/dt|) = 0` yields `r² dθ/dt = const`, so the
  boundary limit `dθ/dt → θ_0` fixes `dθ/dt = r_0² θ_0 / r²` without the printed factor `ε ∈ {±1}`
  (and similarly `dψ/dt = ψ_0 / (r² f)` in `\ref{a1}` and `dφ/dt = √B φ_0 / r²` in `\ref{eqf2}`).
  When `ε = -1`, the printed `ε`-signed angular velocity converges to `-θ_0 ≠ θ_0` for `θ_0 ≠ 0`.
  (Dividing by `dr/dt = ε r_1 √(...)` cancels any overall `ε` difference when forming `dθ/dr`,
  so the closed-form theorem conclusions remain valid.)
- **Counterexample & note**: `Papers.arxiv_2305_18621.erratum_conserved_momentum_sign`
  verifies this mismatch at `ε = -1`, `θ_0 = 1`, `r_0 = 1`; the formalization derives the
  `ε`-free conserved momenta directly from the second-order ODEs.

### 8. Theorems 3.4 and 4.2: Radical Denominator Copy-Paste Typos

- **Source location (`arXiv:2305.18621v1`)**: `main.tex`, Theorem `\ref{thm3-4}` (line 486) and
  Section 4 Theorem 4.2 (line 740).
- **Discrepancy**: In both `t(r)` formulas, the radical denominator prints `√(4 r_1² r² - r_0⁴ θ_0²)`
  (copy-pasted from Theorem 3.2), whereas `θ` is constant (`θ_0 = 0`) and `φ` varies with velocity
  `φ_0`, so the radicand is `4 r_1² r² - r_0⁴ φ_0²` (respectively `4 r_1² r² - B φ_0²` since
  `r_0 = B^(1/4)` in Section 4, where `r_0` on lines 740–741 is also left implicit from `n = 2`).
- **Counterexample & repair**:
  `Papers.arxiv_2305_18621.erratum_thm3_4_and_4_2_radical_typos` checks `(n, B, r_1, φ_0, θ_0, r)
  = (2, 1, 1, 1, 0, 2)` (`√16 ≠ √15`). Repaired in `ScalarFlatAngular.lean` and
  `RicciFlatThroughR0.lean`.

### 9. Appendix Propositions 5.3 and 5.4: Omitted Pole-Exclusion Hypotheses and Limits

- **Source location (`arXiv:2305.18621v1`)**: `main.tex`, Appendix Propositions 5.3 (lines
  799–814) and 5.4 (lines 816–832).
- **Discrepancy**:
  1. Proposition 5.3 states only `x > a > b > c` and `a > d`, omitting `d ≠ 0`, `d > -a` (when
     `d < -a`, `-d ∈ (a, x)` is a non-integrable pole of `f_3` and `h_2 = (b + d)/(a + d) > 1`),
     `d ≠ b`, and `d ≠ -b`.
  2. Proposition 5.4 states `x > a_1 > a_2 > a_3` and `a_1 > a_4 ≥ a_5`, omitting strictness
     `a_4 > a_5` (needed for `a_4 - a_5 ≠ 0` in both `Π`-denominators), `a_4 ≠ a_2`, `a_5 ≠ a_2`,
     and prints `\int_a^x` instead of `\int_{a_1}^x` on line 823.
- **Counterexamples & repair**:
  `Papers.arxiv_2305_18621.erratum_prop5_3_omitted_pole_hypotheses`,
  `Papers.arxiv_2305_18621.erratum_prop5_3_d_lt_neg_a`, and
  `Papers.arxiv_2305_18621.erratum_prop5_4_omitted_pole_hypotheses` witness every excluded case
  (including `¬ IntervalIntegrable` on `[2, 10]` at `d = -3 < -a`). Repaired in
  `PaperLib.Analysis.SpecialFunctions.EllipticIntegralReduction` and `Appendix.lean`.

### 10. Theorems 3.1, 3.3.1, 3.3.2, and 4.1: Sign Conventions for `ε = -1` and `r_1 < 0`

- **Source location (`arXiv:2305.18621v1`)**: `main.tex`, Theorem `\ref{thm3-1}` (lines 263,
  267), Theorem `\ref{thm3-3-1}` (lines 364, 383–388), Theorem `\ref{thm3-3-2}` (lines 442, 446),
  and Theorem `\ref{thm6}` (lines 584, 634–644).
- **Discrepancy**:
  1. Theorems 3.1 and 3.3.2 omit `|·|` around `dr/dt` in the boundary limit
     `lim_{r → r_0} (1 / √f) (dr/dt) = r_1`, fixing the sign of `dr/dt` to match `sign(r_1)` while
     still inserting `ε = ±1` into `t(r) = t_1 + (ε / r_1) [...]`. For `r_1 > 0` and `ε = -1`, this
     reverses the sign of `dt/dr`.
  2. Theorems 3.3.1 and 4.1 state only `r_1 ≠ 0`, allowing `r_1 < 0`. Since the positive fourth roots
     `((...)² + 64 B r_1⁴)^(1/4)` and `(16 B r_1⁴ + B² φ_0⁴ / 3)^(1/4)` correspond to `|r_1| = -r_1`
     rather than `r_1`, taking `r_1 < 0` gives the `E`, `F`, and `Π` terms the opposite sign to
     the ODE integrals `ε / (2 r_1)`, `ε ψ_0 / (2 r_1)`, and `ε √B φ_0 / (2 r_1)`.
- **Counterexample & repair**: `Papers.arxiv_2305_18621.erratum_thm3_1_3_3_1_4_1_negative_r1`
  witnesses all three sign failures (`r_1 = 1, ε = -1` in Theorems 3.1/3.3.2; `r_1 = -1, ε = 1` in
  Theorems 3.3.1 and 4.1). Repaired by assuming `0 < r_1` and using `|dr/dt| / √f` in the
  limiting radial speed conditions.
