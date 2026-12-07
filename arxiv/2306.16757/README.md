# Exploiting Strict Constraints in the Cylindrical Algebraic Covering (`arXiv:2306.16757v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory and worked examples from Philipp Bär, Jasper
Nalbach, Erika Ábrahám, and Christopher W. Brown, *Exploiting Strict Constraints in the
Cylindrical Algebraic Covering* (`arXiv:2306.16757v1`, SMT'23). All definitions, theorems, examples,
and witnesses live inside `namespace Papers.arxiv_2306_16757` and are proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Exploiting Strict Constraints in the Cylindrical Algebraic Covering*
- **Author(s)**: Philipp Bär, Jasper Nalbach, Erika Ábrahám, Christopher W. Brown
- **Copyright**: Copyright (c) 2023 the author(s) (CC BY 4.0)
- **Source**: https://arxiv.org/abs/2306.16757 (`arXiv:2306.16757v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Module Structure

Every mathematical definition, theorem, observation, and worked example in Sections 2, 3, and
Appendix A of the source preprint (`arXiv:2306.16757v1`) is formalized. Section 4
(`sec:benchmarks`) reports empirical `SMT-RAT` benchmark experiments on `SMT-LIB` and contains no
additional mathematical theorems.

- [`Papers/arxiv_2306_16757/`](Papers/arxiv_2306_16757/): Lean 4 module directory.
- [`Papers/arxiv_2306_16757/Defs.lean`](Papers/arxiv_2306_16757/Defs.lean): QFNRA constraints and strictness
  (`ConstraintRel`, `Constraint`, `Formula`), `ℚ`-semialgebraic sets (`IsQSemialgebraic`),
  coordinate projections and vertical cylinders (`projCoords`, `projectSet`, `cylinderSet`,
  `snocHomeomorph`), Euclidean closed balls (`epsBall`), cells (`IsCell`), sign-invariance
  (`IsSignInvariantFor`), truth-invariance and partial unsatisfiability (`IsTruthInvariant`,
  `IsUnsat`), strict-constraint closure lemmas, and maximal sign-invariant cells `S(P, s)`
  (`maxSignInvariantCell`).
- [`Papers/arxiv_2306_16757/Decomposition.lean`](Papers/arxiv_2306_16757/Decomposition.lean): `ℚ`-semialgebraic
  projection stability (`isQSemialgebraic_projectStep`, `isQSemialgebraic_projectSet`),
  cylindrical algebraic decompositions (Definition 1), cylindrical algebraic coverings
  (Definition 2), coordinate-reversal bridge to `TauCeti.IsCAD`, covering projection operators
  (Definition 3), and Theorem 1 (`thm:calc`).
- [`Papers/arxiv_2306_16757/StrictCovering.lean`](Papers/arxiv_2306_16757/StrictCovering.lean): Theorem 2
  (`thm:intervals`), the Figure 2c non-closed projection remark, the concrete Collins covering
  projection operator (`collinsCoveringProj`), Theorem 3 (`thm:calc-ext`) for both arbitrary
  delineating projection operators and `collinsCoveringProj`, and Boolean closed-flag propagation
  (`flaggedCell`, `isUnsat_flaggedCell_propagation`,
  `isUnsat_flaggedCell_propagation_of_dim_le_one`, `isUnsat_flaggedCell_propagation_uniform`).
- [`Papers/arxiv_2306_16757/Witnesses.lean`](Papers/arxiv_2306_16757/Witnesses.lean): explicit
  counterexample witnesses for mixed open/closed flag propagation (`m ≥ 2` lower-dimensional base
  cells), Definition 3 vs. Theorem 3, and Theorem 3's proof-sketch boundary subclaim.
- [`Papers/arxiv_2306_16757/Examples.lean`](Papers/arxiv_2306_16757/Examples.lean): Examples 2, 3, and 4 (`ex:calc`,
  `ex:strict`, `ex:strict-potential`), joint non-vacuity witnesses for Theorems 1–3, and the
  Appendix A 3D example (`sec:3dexample`, including the 4-interval mixed open/closed covering
  `ex3D_mixed_covering_unsat`).

## Source Correspondence

| Source item (`main.tex`) | Lean declaration (`Papers.arxiv_2306_16757.*`) |
| :--- | :--- |
| §2 QFNRA constraints, strictness & formulas (`main.tex:355-366`) | `ConstraintRel`, `ConstraintRel.IsStrict`, `Constraint`, `Formula`, `evalRat` |
| §2 `ℚ`-semialgebraic sets & projection (`main.tex:373-374`) | `IsQSemialgebraic`, `isQSemialgebraic_iff`, `isQSemialgebraic_projectStep`, `isQSemialgebraic_projectSet` |
| §2 Cells, balls, projections & `S(P, s)` (`main.tex:367-381`) | `IsCell`, `epsBall`, `projectSet`, `cylinderSet`, `IsUnsat`, `maxSignInvariantCell` |
| Definition 1: CAD (`main.tex:393-403`) | `IsDecomposition`, `IsAlgebraicDecomposition`, `IsCylindricalDecomposition`, `IsCylindricalAlgebraicDecomposition` |
| Definition 2: CAlC (`main.tex:449-456`) | `IsCovering`, `IsAlgebraicCovering`, `IsCylindricalCovering`, `IsCylindricalAlgebraicCovering` |
| Definition 3: `proj_cov` (`main.tex:485-487`) | `IsCoveringProjOperator`, `collinsCoveringProj`, `isCoveringProjOperator_collinsCoveringProj` |
| Theorem 1 (`thm:calc`, `main.tex:491-496`) | `calc_unsat_of_isCoveringProjOperator`, `calc_unsat` |
| §3 Strict-constraint closure (`main.tex:502, 551`) | `IsUnsat.closure_of_isPositiveStrict`, `isUnsat_closure_of_violates_strict_constraint` |
| Theorem 2 (`thm:intervals`, `main.tex:560-568`) | `closure_cylinderSet_subset_iUnion_of_isClosed` |
| §3 Non-closed projection remark (`main.tex:571`, Fig. 2c) | `exists_isClosed_isCell_not_isClosed_projectStep` |
| Theorem 3 (`thm:calc-ext`, `main.tex:575-593`) | `calc_ext_unsat_of_isDelineatingProjOperator`, `calc_ext_unsat` |
| §3 Flag propagation (`main.tex:597`) | `flaggedCell`, `isUnsat_flaggedCell_propagation`, `isUnsat_flaggedCell_propagation_of_dim_le_one`, `isUnsat_flaggedCell_propagation_uniform` |
| Examples 2–4 (`main.tex:463-526`) | `exFormula_holds_witness`, `nonvacuity_calc_unsat`, `nonvacuity_thm_intervals`, `nonvacuity_calc_ext_unsat`, `exStrictPotential_cover` |
| Appendix A 3D example (`main.tex:774-1025`) | `ex3D_pairwise_sat`, `ex3D_unsat`, `ex3D_closed_interval_I1_unsat`, `ex3D_mixed_covering_unsat` |

## Upstream Libraries Reused

This formalization builds directly on `Mathlib` and `TauCeti.Geometry.RealAlgebraic`:

- `TauCeti.SignInvariant` (`TauCeti.Geometry.RealAlgebraic.SignInvariant`);
- `TauCeti.IsSemialgebraic`, `TauCeti.HasSemialgebraicProjections ℝ`, and
  `TauCeti.IsSemialgebraic.connectedComponentIn` (`TauCeti.Geometry.RealAlgebraic.Semialgebraic.*`);
- `TauCeti.IsCAD` and `TauCeti.exists_isCAD_signInvariant` (`TauCeti.Geometry.RealAlgebraic.CAD.*`);
- `Finset.collinsProjection`, `TauCeti.Delineation`, and
  `TauCeti.nonempty_delineation_of_signInvariant_collinsProjection`
  (`TauCeti.Geometry.RealAlgebraic.Projection.{Collins,Delineability}`, `Stack.Delineation`).

## Formalization Notes

1. **`ℚ`-semialgebraic cells in Definitions 1 and 2 (`main.tex:373, 397, 453`,
   `arXiv:2306.16757`).** Section 2 defines a semialgebraic set as the solution set of a
   quantifier-free formula with integer (equivalently rational) polynomial constraints. We define
   `IsQSemialgebraic` directly as `∃ φ : Formula i, φ.solutionSet = S`, prove projection stability
   (`isQSemialgebraic_projectStep`, `isQSemialgebraic_projectSet`) via Thom-style sign-realization
   encoding on `TauCeti.IsCAD`, and use `IsQSemialgebraic` in both `IsAlgebraicDecomposition`
   (Definition 1) and `IsAlgebraicCovering` (Definition 2).
2. **Concrete covering projection operator for Theorem 3 (`main.tex:485-487, 575-593`,
   `arXiv:2306.16757`).** Definition 3 specifies `proj_cov` abstractly only on inputs whose
   unclosed cells `S(Pⱼ, (s, s'ⱼ))` already cover `{s} × ℝ`, and the proof sketch of Theorem 3
   notes (`main.tex:592`) that a complete proof requires the internal definition of `proj_cov`.
   As witnessed by `Papers.arxiv_2306_16757.exists_isCoveringProjOperator_not_calc_ext`, an
   arbitrary function satisfying only Definition 3 need not satisfy Theorem 3 when `{s} × ℝ` is
   covered only by closures. We prove Theorem 3 both for any delineating projection operator
   (`Papers.arxiv_2306_16757.calc_ext_unsat_of_isDelineatingProjOperator`) and concretely for
   the Collins projection operator over `ℚ` (`Papers.arxiv_2306_16757.collinsCoveringProj`,
   `Papers.arxiv_2306_16757.calc_ext_unsat`), which we prove unconditionally satisfies
   Definition 3 (`Papers.arxiv_2306_16757.isCoveringProjOperator_collinsCoveringProj`) and
   boundary-addition invariance (`Papers.arxiv_2306_16757.collinsCoveringProj_extend_eq`).
3. **Proof route for Theorem 3 (`main.tex:583-593`, `arXiv:2306.16757`).** The proof sketch of
   Theorem 3 states (`main.tex:584`) that for `P_{j'} = P_j` and
   `(s, s'_{j'}) ∈ bound(S(P_j, (s, s'_j)))`, one has
   `S(P_{j'}, (s, s'_{j'})) ⊆ bound(S(P_j, (s, s'_j)))`. In general, a boundary sign-invariant
   cell can extend beyond `cl(S(P_j, (s, s'_j)))`, as shown by
   `Papers.arxiv_2306_16757.exists_boundary_cell_not_subset_closure` using
   `p(x₁, x₂) = (4 x₂ - x₁²)(x₁² + x₂² - 1)` at `(0, 1/2)` and `(0, 0)`. Our proof of Theorem 3
   bypasses this intermediate step by showing directly via Collins delineability that every
   sector over `S(P, s)` lies in some `S(Pⱼ, (s, s'ⱼ))` and every section lies in the closure of
   its adjacent sector, then applying Theorem 2.
4. **Mixed open/closed Boolean flag propagation (`main.tex:549, 597, 1016-1022`,
   `arXiv:2306.16757`).** We formalize mixed open/closed parent coverings directly in
   `isUnsat_flaggedCell_propagation`, showing that `flaggedCell (decide (∀ j, closed j = true))`
   is UNSAT whenever either all parent flags agree or the base cell `S(collinsCoveringProj P, s)`
   is open or a singleton `{s}`. For base dimension `m ≤ 1` (covering `n ≤ 2` and the Appendix A
   `x = 0` covering `ex3D_mixed_covering_unsat`), every maximal sign-invariant cell is open or a
   singleton, so `isUnsat_flaggedCell_propagation_of_dim_le_one` propagates mixed flags
   unconditionally. For `m ≥ 2`, `Papers.arxiv_2306_16757.exists_mixed_flaggedCell_not_unsat`
   witnesses that mixed-flag propagation fails on lower-dimensional base cells (`main.tex:549`
   remarks that the open/closed optimization handles full-dimensional cells). We also keep
   `isUnsat_flaggedCell_propagation_uniform` for uniformly flagged coverings in all dimensions.
   All three counterexample witnesses live in `Papers/arxiv_2306_16757/Witnesses.lean`.
