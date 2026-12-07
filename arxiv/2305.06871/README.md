# Conservation Laws of Mean Field Games Equations (`arXiv:2305.06871v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Roman Kozlov, *Conservation laws of mean field games equations*
(`arXiv:2305.06871v1`, 2023), verified under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) with zero `sorry`s and no additional axioms.

## Mathematical Scope

This formalization covers all mathematical formulations, theorems, remarks, tables, and appendices
in the compiled body of `arXiv:2305.06871v1`:

- **Variational structure (Sections 2 & 7)**: multidimensional separable MFG systems on
  `EuclideanSpace ℝ (Fin d)`, Euler–Lagrange equations for the multidimensional separable,
  state-independent, 1D state-dependent, and 1D state-independent Lagrangians, and the universal
  multidimensional mass-conservation and energy-conservation laws.
- **Noether and Bessel–Hagen theorems (Section 3, Theorem 3.1, Remark 3.2)**: full first-order
  Noether identity, divergence-symmetry conservation laws, the proof that every divergence symmetry
  of the 1D MFG Lagrangian is a Lie point symmetry of the Euler–Lagrange system, and an obstruction
  lemma showing that generators scaling the Lagrangian by a nonzero constant cannot be divergence
  symmetries.
- **Equivalence transformations & determining equations (Section 4 & Appendix B)**: all four
  equivalence transformations preserving the 1D MFG system and mass integral, normal-form reductions
  of special Hamiltonians, Remark 4.3 on the normalization-breaking scaling of `α`, complete
  reduction of the 2nd-order determining system to equations **(I)**–**(IV)**, and complete
  solution of the fourth-order classifying ODE (including the three logarithmic branches).
- **Complete Lie point symmetry classification (Section 4, Theorem 4.1, Table 1, Remark 4.2)**:
  both sufficiency (admissibility) and exact necessity across arbitrary/generic, cubic, power,
  exponential, quadratic (all four Table 1 subcases, with Cole–Hopf elimination under genuine
  coupling), logarithmic (`ln z`), entropic (`z ln z`), and superquadratic-logarithmic
  (`z² ln z + h₂ z²`) Hamiltonians, plus the arbitrary-Hamiltonian dichotomy.
- **Variational symmetries & conservation laws (Section 5, Theorem 5.1, Table 2)**: exact
  variational/divergence characterizations of every admitted symmetry generator, derivations of all
  eight paper conservation laws (`CLG1`, `CLG2`, `CLG3`, `CL4a`, `CL4b`, `CL_c`, `CL4a_mod`,
  `CL5a`) and the two additional logarithmic conservation laws (`conservationLaw_log`,
  `conservationLaw_zlogz`), and the non-divergence proof at the singular power exponent `p = 3/2`.
- **Group transformations, optimal control & non-vacuity (Section 6 & Appendix A)**: Legendre
  derivation of the quadratic Hamiltonian and optimal feedback control, finite one-parameter
  symmetry flows (`X₁`, `X₂`, `X₃`, `X^c`, `Y_4^c`, `X_5^c`) with Lie ODEs, group composition laws,
  `C²` MFG solution invariance, and spatial mass-integral preservation, plus explicit non-degenerate
  exact MFG solutions and formal counterexamples documenting three source discrepancies (see
  [Formalization Notes](#formalization-notes)).

Note on boundary-decay integrals in Section 6: the formalization proves the local differential
conservation laws and exact spatial mass-integral invariance (`∫ m(t, x) dx`) under the finite
symmetry flows, rather than formalizing ad hoc decay-at-infinity integration-by-parts heuristics for
arbitrary global solutions.

## Module-to-Paper Map

| Source section | Lean module | Main declarations |
|---|---|---|
| Section 2.2, 3, 4 | [`Defs.lean`](Papers/arxiv_2305_06871/Defs.lean) | `mfgF1`, `mfgF2`, `IsMfgSolution`, `IsGenuinelyCoupled`, `mfgLagrangian`, `PointGenerator`, `IsLieSymmetry`, `IsDivergenceSymmetry`, `IsVariationalSymmetry`, `IsConservationLaw` |
| Section 4, 5 | [`Generators.lean`](Papers/arxiv_2305_06871/Generators.lean) | `genX1`–`genX3`, `genXf`, `genXa4`, `genYa4`, `genXb4`, `genYb4`, `genXc`, `genXc4`, `genXc5`, `genXLog`, `genYLog`, `genXZLog`, `genYZLog` |
| Section 2, 7 | [`Variational.lean`](Papers/arxiv_2305_06871/Variational.lean) | `separable_eulerLagrange_eq_mfg`, `stateIndep_eulerLagrange_eq_mfg`, `oneDimStateDep_eulerLagrange_eq_mfg`, `mfg_eulerLagrange_eq_system`, `separable_conservation_valueShift`, `separable_conservation_time` |
| Section 3 (Thm 3.1, Rem 3.2) | [`Noether.lean`](Papers/arxiv_2305_06871/Noether.lean) | `noether_identity`, `bessel_hagen_conservation_law`, `bessel_hagen_isLieSymmetry`, `bessel_hagen_theorem`, `noether_theorem`, `not_isDivergenceSymmetry_of_scale_lagrangian` |
| Section 4, Rem 4.3, App B | [`DeterminingEqs.lean`](Papers/arxiv_2305_06871/DeterminingEqs.lean) | `equivTrans1_preserves_mfg`–`equivTrans4_preserves_mfg`, `equivTrans4_preserves_integral`, `remark_alpha_scaling_not_preserving_norm`, `detEq_reduced_system`, `detEq_classifying_ode`, `classify_hamiltonian_ode` |
| Section 4 (Thm 4.1, Table 1, Rem 4.2) | [`SymmetryAdmissibility.lean`](Papers/arxiv_2305_06871/SymmetryAdmissibility.lean) | `isLieSymmetry_zero`, `isLieSymmetry_smul`, `isLieSymmetry_add`, `isLieSymmetry_genX1`–`isLieSymmetry_genXZLog`, `IsGenericHamiltonian`, `IsBasicOrLogSymmetry`, `IsPowerHBasis`, `IsExpHBasis`, `IsQuadraticHBasis`, `IsLogHBasis`, `IsZLogHBasis` |
| Section 4 (Thm 4.1(a)–(b), Rem 4.2) | [`SymmetryClassification.lean`](Papers/arxiv_2305_06871/SymmetryClassification.lean) | `classify_symmetries_generic_H`, `theorem_symmetries_dichotomy`, `classify_symmetries_cubic_H`, `classify_symmetries_power_H`, `classify_symmetries_exp_H` |
| Section 4 (Thm 4.1(c), Table 1) | [`SymmetrySpecialCases.lean`](Papers/arxiv_2305_06871/SymmetrySpecialCases.lean) | `classify_symmetries_quadratic_H`, `classify_symmetries_log_H`, `classify_symmetries_zlog_H`, `classify_symmetries_z2log_H`, `theorem_symmetries_complete` |
| Section 5 (Thm 5.1, Table 2) | [`ConservationLaws.lean`](Papers/arxiv_2305_06871/ConservationLaws.lean) | `isVariationalSymmetry_*`, `isDivergenceSymmetry_*`, `conservationLaw_CLG1`–`conservationLaw_CL5a`, `conservationLaw_log`, `conservationLaw_zlogz`, `theorem_conservation_laws` |
| Section 6, App A | [`GroupTransformations.lean`](Papers/arxiv_2305_06871/GroupTransformations.lean) | `quadratic_optimal_control`, `flowX1_preserves_mfg`–`flowXc5_preserves_mfg`, `flowYc4_preserves_integral`, `flowXc5_preserves_integral`, `quad_soliton_isMfgSolution`, `log_mfg_exact_isMfgSolution`, `zlogz_mfg_exact_isMfgSolution`, `erratum1_log_counterexample`–`erratum3_power_three_halves_log_counterexample` |

## Formalization Notes

Four notes on `arXiv:2305.06871v1` are documented below (three mathematical discrepancies with
compiling counterexamples and repaired theorems, plus one typographical slip in Section 3):

1. Omitted logarithmic exceptional solutions (`H(z) = ln z` and `H(z) = z ln z`) of the classifying
   ODE in Appendix B, Theorem 4.1, and Theorem 5.1, each yielding additional Lie symmetries and
   conservation laws.
2. Omission of the quadratic-Hamiltonian power-coupling scaling branch `X_4^a|_{p=2}` (`γ ≠ 2`)
   from the text of Theorem 4.1(c) (although it appears in Table 1).
3. Unstated exclusion `p ≠ 3/2` in Section 5.2(a) and Theorem 5.1(a), where the formula
   `γ_* = p / (2p - 3)` has a pole and no nonzero multiple of `X_4^a` is a divergence symmetry.
4. Typographical slip in the displayed second-order prolongation formula for `ζ_{xx}^m` in
   Section 3 (`main.tex`, line 680), where `D_x(ζ_x^u)` is written instead of `D_x(ζ_x^m)`.

All references below are to the compiled body of Roman Kozlov, *Conservation laws of mean field
games equations*, `arXiv:2305.06871v1` (`main.tex`, lines 1–3324).

---

### 1. Omitted Logarithmic Hamiltonian Branches in the Classifying ODE, Symmetry Classification, and Conservation-Law Classification

- **Source location (`arXiv:2305.06871v1`)**: Appendix B (classifying equation and Eq. (B.7)–(B.10),
  lines 3278–3307), Section 4 (Theorem 4.1 and Table 1, lines 1107–1298), and Section 5
  (Theorem 5.1 and Table 2, lines 1903–1997).
- **Discrepancy**: Integrating the fourth-order classifying ODE
  `(F₁(t, x, u) z + F₂(t, x, u)) H''''(z) + F₃(t, x, u) H'''(z) = 0` on an open convex interval
  where `F₁ z + F₂ ≠ 0` gives `H'''(z) = C |z + q|^{-r}` with `r = F₃ / F₁`. Integrating three
  times produces power Hamiltonians when `r ∉ {1, 2, 3}`, but produces three logarithmic families
  at the integer exponents `r ∈ {1, 2, 3}`:
  - `H(z) = h ln |z + q| + h₂ z² + h₁ z + h₀` (`r = 3`),
  - `H(z) = h (z + q) ln |z + q| + h₂ z² + h₁ z + h₀` (`r = 2`),
  - `H(z) = h (z + q)² ln |z + q| + h₂ z² + h₁ z + h₀` (`r = 1`).
  While the third family (`z² ln z + h₂ z²`) admits no additional Lie symmetries beyond the
  generic `{X₁, X₂, X₃}` / `{X₁, X₂, X₃, X_f}` algebra, the first two families (for `h₂ = 0`,
  reduced by equivalence transformations to `H(z) = ln z` and the strictly convex entropic
  Hamiltonian `H(z) = z ln z` on `z > 0`) do yield additional Lie point symmetries and additional
  Noether/Bessel–Hagen conservation laws:
  - For `H(z) = ln z` (`z > 0`) and arbitrary `f(m)`, the system admits the extra Lie point
    symmetry `X_{ln} = 2 t ∂_t + x ∂_x + (2 u + t) ∂_u`. When `f(m) = α ln m`, the combination
    `Y_{ln} = X_{ln} + 3 X_f = 2 t ∂_t + x ∂_x + (2 u + (1 + 3 α) t) ∂_u - 3 m ∂_m` is a
    variational symmetry yielding a fourth local conservation law.
  - For `H(z) = z ln z` (`z > 0`) and `f(m) = α m^γ` (`γ ≠ 0`), the system admits the extra Lie
    point symmetry `X_{z ln z} = -t ∂_x + u ∂_u + (1/γ) m ∂_m`. When `γ = -1` (`f(m) = α / m`),
    `Y_{z ln z} = -t ∂_x + u ∂_u - m ∂_m` is a divergence symmetry (with `(V^t, V^x) = (α t, 0)`)
    yielding a fourth local conservation law.
- **Formal counterexamples**:
  - `Papers.arxiv_2305_06871.erratum1_log_counterexample` (`GroupTransformations.lean`): proves
    that `H(z) = ln z` on `(0, ∞)` satisfies `IsGenuinelyCoupled` (with `f(m) = -ln m`, backed by
    the exact solution `log_mfg_exact_isMfgSolution`), does not belong to any of the four special
    families listed in Appendix B (`¬ IsListedSpecialH`), yet admits `genXLog` as a Lie symmetry
    for arbitrary `f` and `genYLog (-1)` as a variational symmetry for `f(m) = -ln m`, neither
    lying in `span {genX1, genX2, genX3}`.
  - `Papers.arxiv_2305_06871.erratum1_zlogz_counterexample` (`GroupTransformations.lean`):
    proves that strictly convex `H(z) = z ln z` on `(0, ∞)` with `f(m) = m⁻¹` satisfies
    `IsGenuinelyCoupled` (backed by `zlogz_mfg_exact_isMfgSolution`), satisfies
    `¬ IsListedSpecialH`, yet admits `genYZLog` as both a Lie symmetry and a divergence symmetry
    outside `span {genX1, genX2, genX3}`.
- **Repaired statements**:
  - Complete 7-family classifying ODE solution: `classify_hamiltonian_ode` and
    `classify_hamiltonian_ode_subinterval` (`DeterminingEqs.lean`).
  - Admissibility and exact necessity for all three logarithmic families: `isLieSymmetry_genXLog`,
    `isLieSymmetry_genXZLog` (`SymmetryAdmissibility.lean`), and `classify_symmetries_log_H`,
    `classify_symmetries_zlog_H`, `classify_symmetries_z2log_H`, `theorem_symmetries_complete`
    (`SymmetrySpecialCases.lean`).
  - Variational/divergence characterizations and conservation laws: `isVariationalSymmetry_genYLog`,
    `isDivergenceSymmetry_log_combo_iff`, `isDivergenceSymmetry_genYZLog`,
    `isDivergenceSymmetry_genXZLog_iff`, `conservationLaw_log`, `conservationLaw_zlogz`, and
    `theorem_conservation_laws` (`ConservationLaws.lean`).

---

### 2. Omitted Power-Coupling Scaling Branch in Theorem 4.1(c)

- **Source location (`arXiv:2305.06871v1`)**: Section 4, Theorem 4.1(c) (lines 1183–1211), in
  contrast to Table 1 (line 1287).
- **Discrepancy**: For the quadratic Hamiltonian `H(z) = z² / 2`, the prose statement of
  Theorem 4.1(c) lists only the Galilean boost `X^c` for arbitrary `f(m)` and `{X_4^c, X_5^c}` for
  `f(m) = α m²`. It omits the scaling symmetry `X_4^a|_{p=2} = 2 t ∂_t + x ∂_x - (2/γ) m ∂_m`
  admitted whenever `f(m) = α m^γ` with `γ ≠ 0, 2` (which is included in the corresponding cell
  `X^c, X_4` of Table 1).
- **Formal counterexample**:
  - `Papers.arxiv_2305_06871.erratum2_quadratic_power_scaling_counterexample`
    (`GroupTransformations.lean`): proves that for `H(z) = z² / 2` and `f(m) = m³` (`γ = 3 ≠ 2`),
    the system satisfies `IsGenuinelyCoupled` and admits `genXa4 2 3` as a Lie point symmetry
    outside `span {genX1, genX2, genX3, genXc}`.
- **Repaired statements**:
  - `isLieSymmetry_genXa4_quadratic` (`SymmetryAdmissibility.lean`),
    `classify_symmetries_quadratic_H`, and `theorem_symmetries_complete`
    (`SymmetrySpecialCases.lean`), capturing all four Table 1 subcases of `H(z) = z² / 2`.

---

### 3. Unstated Singularity `p ≠ 3/2` in the Power-Hamiltonian Variational Symmetry and Conservation Law

- **Source location (`arXiv:2305.06871v1`)**: Section 5.2(a) (lines 1536–1603, Eq. (5.6)–(5.9)) and
  Theorem 5.1(a) (lines 1922–1927).
- **Discrepancy**: For `H(z) = z^p / p` and `f(m) = α m^γ`, the paper states that `X_4^a` becomes
  variational at `γ = γ_* = p / (2p - 3)` without stating the side condition `p ≠ 3/2`. At the
  exponent `p = 3/2` (`H(z) = (2/3) z^{3/2}` on `z > 0`), `2p - 3 = 0` so `γ_*` is undefined.
  While `X_4^a|_{p=3/2}` remains a Lie point symmetry for every `γ ≠ 0`, its Lagrangian residual
  scales the Lagrangian by `-3 / (2 γ) ≠ 0`, so no nonzero multiple `c X_4^a|_{p=3/2}` is a
  variational or divergence symmetry for any `γ ≠ 0` (including the logarithmic-potential case
  `γ = -1`, `F(m) = α ln m`).
- **Formal counterexamples**:
  - `Papers.arxiv_2305_06871.erratum3_power_three_halves_counterexample`
    (`GroupTransformations.lean`): proves for all `ε > 0`, `α ≠ 0`, `γ ≠ 0, -1` that
    `H(z) = (2/3) z^{3/2}` and `f(m) = α m^γ` satisfy `IsGenuinelyCoupled` and admit
    `genXa4 (3/2) γ` as a Lie point symmetry, yet no nonzero multiple `c • genXa4 (3/2) γ` is a
    divergence symmetry.
  - `Papers.arxiv_2305_06871.erratum3_power_three_halves_log_counterexample`
    (`GroupTransformations.lean`): proves the companion negative result for `γ = -1`
    (`F(m) = α ln m`).
- **Repaired statements**:
  - `isVariationalSymmetry_genYa4`, `isDivergenceSymmetry_genXa4_iff`,
    `not_isDivergenceSymmetry_genXa4_three_halves`, `conservationLaw_CL4a`, and
    `theorem_conservation_laws` (`ConservationLaws.lean`) include the explicit side condition
    `2 * p - 3 ≠ 0` (alongside `p ≠ 0` and `p ≠ 1`).

---

### 4. Prolongation Formula Typo in Section 3

- **Source location (`arXiv:2305.06871v1`)**: Section 3 (`main.tex`, line 680, unnumbered displayed
  prolongation formulas following Eq. (3.2)).
- **Note**: The displayed formula for the second-order prolonged coefficient `ζ_{xx}^m` has a
  typographical slip writing `D_x(ζ_x^u)` where `D_x(ζ_x^m)` is intended and used throughout the
  rest of the paper. The formalization (`zetaMxx` in `Defs.lean`) implements the standard
  prolongation formula with `D_x(ζ_x^m)`.

## Source & Attribution

- **Title**: *Conservation laws of mean field games equations*
- **Author(s)**: Roman Kozlov
- **Copyright**: Copyright © 2023 Roman Kozlov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2305.06871 (`arXiv:2305.06871v1`); arXiv math-ph (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion documentation and [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
