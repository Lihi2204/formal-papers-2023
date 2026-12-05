# AC Optimal Power Flow Tightening via Rotated Linear Convex Envelopes (`arXiv:2310.14463`)

Formalization in Lean 4 (`v4.36.0`) of the rotated QC and Linear Rotated QC (LRQC)
relaxations of the AC Optimal Power Flow (AC OPF) problem, proved strictly under **standard Lean
axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All references below cite compiled line numbers and equations from
`main2.tex` of `arXiv:2310.14463` (compiled with `\arxivtrue`).
Every discrepancy listed here is disproved on genuine, well-formed power networks or valid
trigonometric intervals in [`Errata.lean`](Papers/arxiv_2310_14463/Errata.lean) (or repaired directly in the corresponding
module as noted).

### E1. Receiving-End Rotation Angles and Missing `(2\delta_{lm} + \psi_l + \psi_m)` Flow Rotation

- **Source locations**: Section IV.A, lines 386 and 430–434 (`(9c)`–`(9d)`); Section IV.B,
  lines 474–479 (`(10l)`–`(10m)`); Section VII, lines 848–853 (`(14e)`–`(14f)`).
- **Note**:
  1. In `(9c)`–`(9d)`, receiving-end active/reactive power flows on branch `lm` (to bus `m`)
     are rotated by the sending-bus angle `\psi_l` rather than the receiving-bus angle `\psi_m`,
     violating nodal power conservation at bus `m` whenever `\psi_l ≠ \psi_m`.
  2. In `(10l)`–`(10m)` and `(14e)`–`(14f)`, the receiving-end branch flows use unrotated
     `\tilde{c}_{lm}, \tilde{s}_{lm}` (only rotated by `\delta_{lm} + \psi_m` on `w_{mm}` without
     rotating `(\tilde{c}_{lm}, \tilde{s}_{lm})` by `2\delta_{lm} + \psi_l + \psi_m`). Even when
     `\psi = 0`, branches with nonzero series admittance angle `\delta_{lm} ≠ 0` render the exact
     AC operating point infeasible under the literal formulas.
- **Counterexamples**: [`erratum_literal_rotFlow_breaks_kcl`](Papers/arxiv_2310_14463/Errata.lean#L83) and
  [`erratum_literal_rqcRecv_excludes_ac_even_zero_rot`](Papers/arxiv_2310_14463/Errata.lean#L120) on
  `exampleTwoBusInductiveNetwork`.
- **Amended formulations**:
  [`IsRotatedACLineFlowEquations`](Papers/arxiv_2310_14463/RotatedOPF.lean#L330),
  [`IsRQCLineFlowEquations`](Papers/arxiv_2310_14463/RotatedQCRelaxation.lean#L361), and
  [`IsLRQCLineFlowEquations`](Papers/arxiv_2310_14463/LRQCRelaxation.lean#L315), which restore `\psi_m` on receiving
  flows and rotate `(\tilde{c}_{lm}, \tilde{s}_{lm})` by `2\delta_{lm} + \psi_l + \psi_m`. (Likewise,
  bus/generator indices in `(10a)`–`(10c)` and `(10f)`–`(10g)` are aligned per bus.)

### E2. Nonconvexity of Literal `\tilde{\ell}_{lm}` Current Equation `(10o)` / `(14h)`

- **Source locations**: Section IV.B, lines 482–485 (`(10o)`); Section VII, lines 856–859
  (`(14h)`).
- **Note**: Equations `(10o)` and `(14h)` define `\tilde{\ell}_{lm}` linearly in terms of
  squared voltage magnitudes `V_l^2` and `V_m^2` instead of the lifted squared voltage variables
  `w_{ll}` and `w_{mm}` (whereas the convex quadratic McCormick linking allows `V_i^2 < w_{ii}`).
  Whenever voltage magnitudes are not fixed (`\underline{V}_i < \overline{V}_i`), the resulting
  quadratic equality renders the literal RQC/LRQC feasible set nonconvex.
- **Counterexample**: [`erratum_literal_ell_nonconvex`](Papers/arxiv_2310_14463/Errata.lean#L220) on the well-formed
  variable-voltage 2-bus network `twoBusVarVoltageNet`, where two lifted AC points at `V_1 = 1`
  and `V_1 = 2` satisfy the literal equation, yet their midpoint violates it (`9 / 4 ≠ 5 / 2`).
- **Amended formulations**: [`IsRQCCurrentBounds`](Papers/arxiv_2310_14463/RotatedQCRelaxation.lean#L471) and
  [`IsLRQCCurrentBounds`](Papers/arxiv_2310_14463/LRQCRelaxation.lean#L425) express `\tilde{\ell}_{lm}` linearly in
  `w_{ll}, w_{mm}, \tilde{c}_{lm}, \tilde{s}_{lm}`, enabling
  [`convex_isRQCFeasible`](Papers/arxiv_2310_14463/RotatedQCRelaxation.lean#L1169) and
  [`convex_isLRQCFeasible`](Papers/arxiv_2310_14463/LRQCRelaxation.lean#L947).

### E3. Outer Circular-Arc Polytope Extreme Points, Angle Combination, and `(14i)` Notation

- **Source locations**: Section V, lines 587, 603–605 (Algorithm 1), and 621–630 (`(11)`);
  Section VII, lines 860–872 (`(14i)`).
- **Note**:
  1. *(Missing arc endpoints)*: Lines 587, 621–630, and 860–866 list only the `N_{seg}` tangent
     intersection points (`4 N_{seg}` lifted corners), omitting the two circular-arc endpoints
     `(\cos L, \sin L)` and `(\cos U, \sin U)`, which therefore lie outside the convex hull.
  2. *(Missing step-size guard)*: Without `(U - L) / N_{seg} < \pi`, Algorithm 1 intersections of
     consecutive tangent lines become undefined when the lines are parallel (e.g., `[0, \pi]` with
     `N_{seg} = 1`).
  3. *(Unsatisfiable angle convex-combination equation)*: Including
     `\theta_{lm} = \sum_k \lambda_k \eta_3^{(k)}` alongside
     `(\cos x, \sin x) = \sum_k \lambda_k (\eta_{1,2}^{(k)})` on the 2D planar circular-arc
     polytope forces `(x, \cos x, \sin x)` to lie in an affine 2-plane over `[L, U]`, which is
     impossible for any nonlinear arc of positive length.
  4. *(Index and product notation typos in `(14i)`)*: Line 862 prints `k = 1, \ldots, N_{seg}`
     and `\eta^{(k)}_{lm,3}` instead of `4 N_{seg}` and `\xi^{(k)}_{lm,3}`, and lines 871–872
     write `V_l V_m \widecheck{C}'_{lm} \widecheck{S}'_{lm}` for the convex-hull product terms.
- **Counterexamples**: [`erratum_omitted_arc_endpoints_miss_circle`](Papers/arxiv_2310_14463/Errata.lean#L301),
  [`erratum_parallel_tangents_no_intersection`](Papers/arxiv_2310_14463/Errata.lean#L308), and
  [`erratum_arcPolytope_angle_convex_combo_unsatisfiable`](Papers/arxiv_2310_14463/Errata.lean#L321).
- **Formalized statement**:
  [`Optimization.arcPolytopeVertices`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Optimization/Convex/TrigEnvelope/CircularArcPolytope.lean)
  retains all `N_{seg} + 2` planar vertices (`4(N_{seg} + 2)` box-lifted corners) under the
  explicit hypothesis `(U - L) / N_{seg} < \pi`, and
  [`IsLRQCTrilinearLinking`](Papers/arxiv_2310_14463/LRQCRelaxation.lean#L373) omits the linear angle-combination
  constraint while keeping `x` coupled via the curvature-aware envelopes and shifted angle bounds.

### E4. Curvature-Aware Trigonometric Envelopes (`(12)`–`(13)`, `(16)`–`(28)`, Algorithm 2)

- **Source locations**: Section VI, lines 757–761 (`(12)`) and 782–815 (`(13a)`–`(13c)`);
  Appendix (`\ifarxiv`), lines 1835–1839 (`(16)`), 1854–1868 (`(17)`–`(18)`), 1887–1890 (`(20)`),
  1901–1904 (`(22)`), 1915–1962 (Algorithm 2, with `|\mathcal{Z}| < 1` at 1933 and `dG/d\theta = 0`
  at 1941–1942), 1973–1985 (`(23a)`–`(23d)`), 1991–2003 (`(24a)`–`(24d)`), 2017–2021 (`(25)`),
  2027–2058 (`(26a)`–`(26c)`), 2066–2078 (`(27a)`–`(27d)`), and 2084–2096 (`(28a)`–`(28d)`).
- **Note**:
  1. *(Spurious `-\psi_l`)*: In `(12)`, `(16)`, and `(25)`, the linear secant factor
     `(\theta_{lm} - \overline{\theta}_{lm} - \psi_l)` shifts `x = \theta_{lm} - \delta_{lm} - \psi_l`
     by an extra `-\psi_l` (and `(18)` drops `-\psi_l` inside `\cos`), preventing `F` and `H`
     from vanishing at the endpoints.
  2. *(Vacuous `|\mathcal{Z}| < 1` branch)*: By Rolle's / Mean Value Theorem, `dF/d\theta = 0`
     and `dH/d\theta = 0` **always** have an interior root on every non-degenerate interval
     `L < U`, so "no roots of `dF/d\theta = 0`" cannot distinguish constant-curvature intervals
     from inflection-containing intervals in `(13)`, `(18)`, `(26)`, and Algorithm 2.
  3. *(Inflection-point root of `dG/d\theta = 0`)*: Because `dG_{lo}/dx = \cos x \cdot (x - U)`
     on `L ≤ x ≤ U`, any interior inflection point `\cos x = 0` is itself a root of `dG/dx = 0`;
     selecting that inflection point yields a tangent line crossing the curve rather than an outer
     tangent line.
  4. *(Collapsing secant-chord bounds on constant-curvature intervals)*: Sub-equations
     `(23c)`–`(23d)` (lines 1980–1983), `(24c)`–`(24d)` (lines 1998–2001), `(27c)`–`(27d)`
     (lines 2073–2076), and `(28c)`–`(28d)` (lines 2091–2094) print the same secant chord formula
     for both `\underline{L}` and `\overline{L}` in constant-curvature cases, forcing
     `\widecheck{C}', \widecheck{S}'` onto the secant chord and excluding the true curve.
  5. *(Swapped boundary points and piecewise guard syntax in `(23)`–`(24)`, `(27)`–`(28)`)*:
     Sub-equations `(23b)`, `(24b)`, `(27b)`, and `(28b)` (lines 1979, 1997, 2072, 2090) swap
     `\underline{\mathcal{R}}_{lm}` and `\overline{\mathcal{R}}_{lm}` in the negative-to-positive
     curvature branches (e.g., `(24b)` and `(28b)` omit `\overline{\mathcal{R}}_{lm}` altogether),
     and `(23)`–`(24)` / `(27)`–`(28)` present conditional `if x ∈ [...]` piecewise formulas rather
     than globally valid affine inequalities across `[L, U]`.
  6. *(Missing inflection secant fallback)*: Even on a valid inflection interval of span `≤ \pi`,
     an endpoint tangent on one strictly-signed subinterval can cross the curve at the opposite
     endpoint (so no valid endpoint-tangent boundary root exists there), requiring a secant-chord
     fallback that is absent from `(13)`, `(23)`–`(28)`, and Algorithm 2.
- **Counterexamples**: [`erratum_spurious_psi_in_F_nonvanishing_endpoint`](Papers/arxiv_2310_14463/Errata.lean#L393),
  [`erratum_rolle_vacuous_zero_root_branch`](Papers/arxiv_2310_14463/Errata.lean#L442),
  [`erratum_dG_root_inflection_not_valid_tangent_bound`](Papers/arxiv_2310_14463/Errata.lean#L471),
  [`erratum_identical_secant_chord_collapses_envelope`](Papers/arxiv_2310_14463/Errata.lean#L508), and
  [`erratum_inflection_endpoint_tangent_crosses_opposite_endpoint`](Papers/arxiv_2310_14463/Errata.lean#L537).
- **Formalized statement**: [`CosineCurvature`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Optimization/Convex/TrigEnvelope/CosineCurvature.lean)
  and [`CurvatureTrigEnvelope`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Optimization/Convex/TrigEnvelope/CurvatureTrigEnvelope.lean)
  classify curvature directly via the second-derivative sign of `\cos` and `\sin` on `[L, U]`
  (span `≤ \pi`). On constant-curvature intervals, `InPolyCosEnvelope` / `InPolySinEnvelope` pair
  the secant chord on the concave/convex side with tangent lines on the opposite side; on
  inflection intervals (`IsCosConvexConcave` / `IsCosConcaveConvex`), they enforce globally valid
  outer tangent lines on **both** upper and lower sides whenever the opposite-endpoint tangent
  condition holds (`cos L ≤ cosTangent U L`, etc.), falling back to `cosSecant` (or the sine
  secant) otherwise.

### E5. Bus-vs-Generator Cost Summation Index in QC Objective `(5a)`

- **Source location**: Section III, line 303 (`(5a)`).
- **Note**: Equation `(5a)` sums the quadratic generation cost over bus indices
  `i \in \mathcal{N}` rather than generator indices `k \in \mathcal{G}` (unlike `(1a)` and
  `(10a)`), which differs whenever `|\mathcal{N}| ≠ |\mathcal{G}|` (e.g., networks with
  zero-generator load buses or multiple generators per bus, such as `exampleTwoBusInductiveNetwork`).
- **Formalized statement**: [`qcObjective`](Papers/arxiv_2310_14463/QCRelaxation.lean#L280) sums generation costs over
  `k : Gen`, matching `acObjective` and `rqcObjective`.

### Note on Section VIII Angle Reporting

- Line 1009 of `main2.tex` states `\psi^\dagger_l = -85^\circ`, whereas Section X.1 and Table I
  report `+85^\circ` (a `180^\circ` shift / sign convention difference). Because Section VIII's
  `1°` sweep searches over `[-90°, 90°]`, both `±85°` lie inside the sweep range;
  [`suggestedRotationAngle`](Papers/arxiv_2310_14463/AngleAndSegmentSelection.lean#L116) records `-85 * π / 180` matching
  Section VIII line 1009.

## Source & Attribution

- **Title**: *Tightening QC Relaxations of AC Optimal Power Flow through Improved Linear Convex Envelopes*
- **Author(s)**: Mohammad Rasoul Narimani, Daniel K. Molzahn, Katherine R. Davis, Mariesa L. Crow
- **Copyright**: Copyright © 2023 Mohammad Rasoul Narimani, Daniel K. Molzahn, Katherine R. Davis, Mariesa L. Crow (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2310.14463 (`arXiv:2310.14463`); arXiv math.OC (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Source version**: `arXiv:2310.14463` (`main2.tex`, compiled with `\arxivtrue` so the full Appendix is active).
- **Deductive vs. numerical scope**:
  - Formalized completely: Section II (polar AC OPF `(1a)`–`(1l)`), Section III (traditional QC relaxation `(2)`–`(5)`), Section IV (bus-rotated AC OPF `(6)`–`(9)` and repaired multi-angle RQC relaxation `(10)`), Sections V–VII & Appendix (circular-arc outer polytope lifting `(11)`, curvature-aware polyhedral cosine/sine envelopes `(12)`–`(13)` and `(16)`–`(28)`, repaired LRQC relaxation `(14)`, strict tightening and zero-gap separation over QC), Section VIII (`1°` sweep geometry over `[-90°, 90°]` and trigonometric bounding-box area surrogate), and Section IX (monotone excess-area convergence as `N_{seg}` increases through `3 < 6 < 12 < 22` and `N_{seg} = 5`).
  - Explicitly out of formal scope: Section VIII's numerical `convhulln`/Monte-Carlo 6D polytope volume evaluator (modeled analytically via the branch trigonometric bounding-box area surrogate `trigBoundingBoxArea` and `busIncidentVolScore`), Section X's empirical PGLib-OPF case-study tables and optimality-gap experiments `(15)` (see `## Formalization Notes` on the Section VIII `-85°` vs. Section X.1 `85°` angle notation), and floating-point root-finding implementations for the Appendix bisection/Newton solvers computing `\underline{\mathcal{R}}_{lm}, \overline{\mathcal{R}}_{lm}` (replaced constructively by existence, uniqueness, and tangent-envelope proofs in `CosineCurvature` and `CurvatureTrigEnvelope`).
- **Source discrepancies**: Formalization identified five classes of literal statement discrepancies in `arXiv:2310.14463` (`E1`–`E5`), each documented (with compiling counterexamples on well-formed carriers in [`Errata.lean`](Papers/arxiv_2310_14463/Errata.lean) for `E1`–`E4` and direct repair in [`QCRelaxation.lean`](Papers/arxiv_2310_14463/QCRelaxation.lean) for `E5`) in `## Formalization Notes`.

## Shared Mathematical Infrastructure (`PaperLib`)

Reusable convex-optimization and trigonometric-envelope machinery sits in shared `PaperLib` leaf modules:

- [`PaperLib/Optimization/Conic/PolarLift.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Optimization/Conic/PolarLift.lean): rotated second-order cone (`rotatedSecondOrderCone`) and fixed-radius quadratic disk (`quadraticDisk`) convexity.
- [`PaperLib/Optimization/TrigEnvelope/QuadraticMcCormick.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Optimization/Convex/TrigEnvelope/QuadraticMcCormick.lean): quadratic envelope `Optimization.IsQuadEnvelope`, 4- and 16-corner box-lifting vertices, marginal linking identities, and convex-hull convexity.
- [`PaperLib/Optimization/TrigEnvelope/QCTrigEnvelope.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Optimization/Convex/TrigEnvelope/QCTrigEnvelope.lean): classical QC cosine and sine envelopes `Optimization.InQCCosEnvelope` and `Optimization.InQCSinEnvelope`.
- [`PaperLib/Optimization/TrigEnvelope/CircularArcPolytope.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Optimization/Convex/TrigEnvelope/CircularArcPolytope.lean): `N + 2`-vertex outer circular-arc polytope `arcPolytopeVertices` (including arc endpoints and tangent intersections under `(U - L) / N < π`), inclusion of the unit circular arc, and closed-form shrinking excess area `arcPolytopeExcessArea` tending to `0`.
- [`PaperLib/Optimization/TrigEnvelope/CosineCurvature.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Optimization/Convex/TrigEnvelope/CosineCurvature.lean): Rolle-safe curvature classification on intervals of length `≤ π`, inflection-point tangent roots `\underline{\mathcal{R}}, \overline{\mathcal{R}}`, and piecewise tangent/secant soundness for cosine and sine.
- [`PaperLib/Optimization/TrigEnvelope/CurvatureTrigEnvelope.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Optimization/Convex/TrigEnvelope/CurvatureTrigEnvelope.lean): `N_{tan}`-segment curvature-aware polyhedral envelopes `Optimization.InPolyCosEnvelope` and `Optimization.InPolySinEnvelope`.

## Paper Module Map (`namespace Papers.arxiv_2310_14463`)

| Paper Section | Lean Module | Key Declarations |
|---|---|---|
| Umbrella | [`Papers/arxiv_2310_14463.lean`](Papers/arxiv_2310_14463/) | Public re-export of all 8 paper submodules |
| Sec. II `(1a)`–`(1l)` | [`NetworkAndACOPF.lean`](Papers/arxiv_2310_14463/NetworkAndACOPF.lean) | `PowerNetwork`, `ACOperatingPoint`, `IsWellFormed`, `IsACOPFFeasible`, `polar_*`, `ac_current_sq_eq`, 2-bus & cyclic 3-bus witnesses |
| Sec. III `(2)`–`(5)` | [`QCRelaxation.lean`](Papers/arxiv_2310_14463/QCRelaxation.lean) | `QCRelaxationPoint`, `IsQCFeasible`, `liftACToQC_isQCFeasible`, `qc_ell_nonneg`, `convex_isQCFeasible`, `qcObjective_convexOn`, `exampleThreeBusQC_strict_slack_witness` |
| Sec. IV.A `(6)`–`(9)` | [`RotatedOPF.lean`](Papers/arxiv_2310_14463/RotatedOPF.lean) | `rotP`, `rotQ`, `unrotP`, `unrotQ`, `rotateACPoint`, `IsRotatedACOPFFeasible`, `isRotatedACOPFFeasible_rotateACPoint_iff`, `rotated_ac_current_sq_eq`, `exampleTwoBusRotatedAC_feasible` |
| Sec. IV.B `(10)` | [`RotatedQCRelaxation.lean`](Papers/arxiv_2310_14463/RotatedQCRelaxation.lean) | `RotatedQCPoint`, `IsRQCFeasible`, `liftACToRQC_isRQCFeasible`, `rqc_ell_nonneg`, `convex_isRQCFeasible`, `rqcObjective_convexOn`, `exampleTwoBusRQC_feasible` |
| Sec. V–VII `(11)`–`(14)` | [`LRQCRelaxation.lean`](Papers/arxiv_2310_14463/LRQCRelaxation.lean) | `LRQCPoint`, `IsLRQCFeasible`, `liftACToLRQC_isLRQCFeasible`, `lrqc_ell_nonneg`, `convex_isLRQCFeasible`, `lrqcObjective_convexOn`, `exampleTwoBusLRQC_feasible` |
| Sec. V–VII Tightening | [`LRQCTightening.lean`](Papers/arxiv_2310_14463/LRQCTightening.lean) | `inPolyCosEnvelope_excludes_qc_slack_witness`, `arcPolytope_excludes_qc_box_witness`, `exampleTwoBusLRQC_exact_zero_gap_vs_qc_strict_gap` |
| Sec. VIII–IX | [`AngleAndSegmentSelection.lean`](Papers/arxiv_2310_14463/AngleAndSegmentSelection.lean) | `sweepAngle`, `suggestedRotationAngle`, `trigBoundingBoxArea`, `bestSweepAngle`, `branchPolytopeExcessArea_benchmark_chain`, `tendsto_branchPolytopeExcessArea_zero` |
| Discrepancies | [`Errata.lean`](Papers/arxiv_2310_14463/Errata.lean) | Compiling counterexamples for E1–E4 on well-formed networks and trigonometric intervals |
