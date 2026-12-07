# A Poly-algorithmic Approach to Quantifier Elimination

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of the compiled mathematical definitions, theorems, remarks,
poly-algorithmic soundness properties, and Piano Movers case study from James H. Davenport,
Zak P. Tonks, and Ali K. Uncu, *A Poly-algorithmic Approach to Quantifier Elimination*
(`arXiv:2302.06814`), unconditionally proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2302_06814`.

## Source & Attribution

- **Title**: *A Poly-algorithmic Approach to Quantifier Elimination*
- **Author(s)**: James H. Davenport, Zak P. Tonks, Ali K. Uncu
- **Copyright**: Copyright © 2023 James H. Davenport, Zak P. Tonks, Ali K. Uncu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2302.06814 (`arXiv:2302.06814v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

The staged LaTeX source `main.tex` compiles with `\SYNASCtrue`
and `\JSCfalse`. Every mathematical definition, equation, theorem, remark, soundness property,
and algebraic case study in the compiled text (Sections 1, 2, 3, 4, and 6.1) is formalized with
zero `sorry`s under standard Lean axioms. Section 5 (`Witnesses`, lines 436–467) lies inside
`\ifSYNASC\else ... \fi` and is not compiled in `arXiv:2302.06814`; Sections 6.2–6.5 and
Section 7 describe empirical Maple timing benchmarks and future work.

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2302_06814/Defs.lean` | Real QE formulas (`eq:QE`), Tarski formulas bridged to `Cslib.Logic.RealArithmetic.Formula`, IQERs (`eq:QE2`), VTS test-points and Definition 1 (`defn:virtual-substitution`), curtains (Definitions 2–4, `def:implicit_explicit`), and the equational-constraint Lazard projection `P_L^{{f}}` |
| `Papers/arxiv_2302_06814/TarskiCAD.lean` | Integer-coefficient Tarski-definable CAD existence (`exists_isCAD_signInvariant_tarski`), `IsTarski` closure lemmas, and Tarski-preserving cell-disjunction quantifier elimination (`cad_qe_tarski_formula_disjunction_tarski`) |
| `Papers/arxiv_2302_06814/VirtualTermSubstitution.lean` | Section 2 filter-based test-point decision theory, recursive VTS (`main.tex:236`), existential and universal elimination (`eq:VTS`, `main.tex:238–240`), constructive linear and quadratic elimination sets, and a linear VTS witness |
| `Papers/arxiv_2302_06814/Curtains.lean` | Section 3.4 union-of-fibers characterization (`main.tex:305`), nullification locus characterizations, explicit/implicit/mixed curtain trichotomy with non-degenerate witnesses (`x*z + y`, etc.), and Lazard delineation isolation of point-curtains |
| `Papers/arxiv_2302_06814/AnalyticResultantLifting.lean` | Complex analytic Puiseux–resultant lifting proving sign-invariance of companion polynomials on sections of a non-nullified equational constraint under constant Lazard valuation of `P_L^{{f}}` |
| `Papers/arxiv_2302_06814/PointCurtainCAD.lean` | Section 3 sign-invariant CAD QE (both general and `IsTarski`-preserving), equational constraints, Gröbner basis ideal invariance, unconditional resultant propagation, Partial CAD early propagation, Theorem 1 (`thm:point-curtains`), Remark 1 counterexample, 1D-curtain sharpness counterexample, and a non-degenerate joint-hypothesis witness |
| `Papers/arxiv_2302_06814/PolyAlgorithm.lean` | Section 4 VTS termination form (`eqn:vts-termination`), homogeneous quantifier distribution, poly-algorithmic soundness, early termination, multi-step incremental CAD extension without relifting, and Section 6.1 Piano Movers Problem |

## Compiled Source Coverage

All declarations below reside in `namespace Papers.arxiv_2302_06814`.

| Compiled Source Item (`main.tex`) | Lean Declaration(s) |
| :--- | :--- |
| Real QE formula, Tarski formula, QE solution (`eq:QE`, `main.tex:186–190`) | `RelOp`, `RealFormula`, `RealFormula.IsTarski`, `RealFormula.ofCslib`, `RealFormula.isTarski_ofCslib`, `RealFormula.solutionSet_ofCslib`, `PrenexFormula`, `evalQuantifiers`, `IsQESolution` |
| Intermediate Quantifier Elimination Result (`eq:QE2`, `main.tex:191–195`) | `IQER` |
| Definition 1 (`defn:virtual-substitution`, `main.tex:231–234`) | `TestPoint`, `IsVirtualSubstitution`, `isVirtualSubstitution_iff`, `isVirtualSubstitution_exact_iff` |
| Recursive VTS on non-atomic formulas (`main.tex:236`) | `TestPoint.DecidesPolys`, `recursiveVTS`, `isVirtualSubstitution_recursiveVTS` |
| Existential VTS elimination (`eq:VTS`, `main.tex:238`) | `IsCompleteEliminationSet`, `vts_exists_iff`, `isCompleteEliminationSet_of_covers_roots`, `linearEliminationSet`, `isCompleteEliminationSet_linear`, `quadraticEliminationSet`, `isCompleteEliminationSet_quadratic`, `linearExactAtomVTS`, `isVirtualSubstitution_linearExactAtomVTS`, `vts_linear_nonvacuity_witness` |
| Universal VTS via double negation (`main.tex:240`) | `vts_forall_iff_not_exists_not`, `vts_forall_iff` |
| Sign-invariant CAD quantifier evaluation & Tarski disjunction (`main.tex:251–259`) | `TruthInvariantOn`, `truthInvariantOn_of_signInvariant_polys`, `cad_exists_step`, `cad_forall_step`, `cad_quantifier_step`, `exists_realFormula_of_isSemialgebraic`, `IsTarskiSemialgebraic`, `IsTarskiCAD`, `exists_isCAD_signInvariant_tarski`, `cad_qe_tarski_formula_disjunction`, `cad_qe_tarski_formula_disjunction_tarski`, `exists_isQESolution_cad`, `exists_isQESolution_cad_tarski` |
| Single equational constraint reduction (`main.tex:279`) | `truthInvariantOn_ec_of_signInvariant_on_zeroSet` |
| Multiple ECs, ideal / Gröbner basis invariance & resultants (`eq:multiple`, `main.tex:283–292`) | `zeroSet_iInter_eq_of_ideal_span_eq`, `resultant_eval_eq_zero_of_common_root` |
| Definition 2 (`main.tex:299–305`): curtains as unions of fibers | `IsCurtain`, `isCurtain_iff_eq_preimage_init`, `isCurtain_preimage_init_subset_zeroSet` |
| Definition 3 (`main.tex:307–312`): curtain foot & point-curtain | `HasCurtainAt`, `HasPointCurtainAt`, `nullificationLocus`, `HasIsolatedPointCurtainAt`, `OnlyPointCurtains`, `hasCurtainAt_iff_subset_nullificationLocus`, `mem_nullificationLocus_iff_map_eq_zero`, `mem_nullificationLocus_iff_forall_coeff_eval_zero`, `mem_nullificationLocus_iff_lazardExponent_ne_zero` |
| Definition 4 (`def:implicit_explicit`, `main.tex:317–322`): explicit, implicit, and mixed curtains | `IsExplicitCurtain`, `ContainsExplicitCurtain`, `IsImplicitCurtain`, `IsMixedCurtain`, `curtain_trichotomy`, `curtain_types_pairwise_disjoint`, `pointCurtainPoly`, `implicitPointCurtain_witness`, `explicitCurtain_witness`, `mixedCurtain_witness` |
| Partial CAD early truth propagation (`main.tex:332–345`) | `partial_cad_exists_early_true`, `partial_cad_forall_early_false` |
| Theorem 1 (`thm:point-curtains`, `main.tex:353–354`): EC Lazard projection `P_L^{{f}}` sufficiency for point-curtains | `ecLazardProjection`, `exists_lazardDelineation_ec_signInvariant`, `exists_semialgebraicStack_signInvariant_singleton`, `point_curtain_ec_lazard_cad_lift`, `exists_signInvariant_cad_of_pointCurtains`, `exists_signInvariant_cad_of_pointCurtains_irreducible`, `exists_local_stack_at_isolated_pointCurtain`, `thm_point_curtains_nonvacuity_witness`, `nonPointCurtain_ec_lazardProjection_insufficient` |
| Remark 1 (`main.tex:356–357`): sign-invariance without Lazard-invariance | `remark1_signInvariant_not_lazardInvariant` |
| VTS termination form & quantifier distribution (`eqn:vts-termination`, `main.tex:372–375`) | `Quantifier.canonicalBool`, `Quantifier.canonicalList`, `Quantifier.canonicalFormula`, `RealFormula.liftQuant`, `homogeneousBlock_distrib_canonicalBool`, `homogeneousBlock_distrib_canonicalList`, `evalQuantifiers_liftQuant`, `vtsTerminationFormula`, `vts_termination_distrib_iqers` |
| Poly-algorithmic QE soundness & early termination (`main.tex:378–405`) | `polyAlgorithm_sound`, `polyAlgorithm_early_termination_exists`, `polyAlgorithm_early_termination_forall`, `polyAlgorithm_fully_quantified_dichotomy`, `polyAlgorithm_exists_qe`, `polyAlgorithm_exists_qe_tarski` |
| Incremental CAD extension without relifting (`main.tex:420–421`) | `incremental_cad_extend_one`, `dropLeading`, `lazardProjDown`, `incremental_cad_extend_multi`, `incremental_cad_extend_multi_repurpose` |
| Section 6.1 Piano Movers Problem (`main.tex:471–484`) | `pianoMoversFormula`, `pianoMoversPrenex`, `pianoMoversPrenex_holds_iff`, `pianoMoversPoly`, `pianoMoversQuartic`, `pianoMoversPoly_factorization`, `pianoMoversPoly_associated`, `pianoMoversQuartic_irreducible`, `pianoMoversQuartic_degree_a`, `pianoMoversFormula_elim_bcd`, `pianoMoversFormula_iff`, `pianoMoversPrenex_isQESolution`, `pianoMoversFormula_three`, `not_pianoMoversFormula_two` |

## Formalization Notes

- **Section 6.1 (`main.tex:482–483`)**: The paper states the factorization of
  $-a^6 + a^4 r^2 + 2 a^5 - 2 a^3 r^2 - 2 a^4 + a^2 r^2$ into
  $a^2 (a^4 - a^2 r^2 - 2 a^3 + 2 a r^2 + 2 a^2 - r^2)$ up to the unit $-1$ in
  $\mathbb{R}[a, r]$; both the exact equality (`pianoMoversPoly_factorization`) and the
  associatedness relation (`pianoMoversPoly_associated`) are proved alongside irreducibility
  (`pianoMoversQuartic_irreducible`) and degree 4 in $a$ (`pianoMoversQuartic_degree_a`).

## Upstream Libraries Reused

- **`CslibFrontier`** (`CslibFrontier.Logics.RealArithmetic.Basic`): `Cslib.Logic.RealArithmetic.Formula`, `Cslib.Logic.RealArithmetic.Term.toPolynomial`, `Cslib.Logic.RealArithmetic.Formula.solutionSet`.
- **`TauCeti`**: `TauCeti.IsCAD`, `TauCeti.IsSemialgebraic`, `TauCeti.IsSemialgebraicStack`, `TauCeti.LazardDelineation`, `TauCeti.SignInvariant`, `TauCeti.IsAnalyticSubmanifold`, `TauCeti.exists_isCAD_lazardValuationReindex_eq`, `TauCeti.IsCAD.exists_isCAD_lazardValuation_eq_of_lazardDelineation_reindex`, `TauCeti.exists_complexification_isLazardEvaluator_analytic_units`, `TauCeti.Polynomial.exists_analyticOnNhd_nonmonic_laurent`, `MvPolynomial.roots_lazardEval_eq_map_of_laurent`, `Finset.lazardProjection`, `Finset.integerProjection`, `TauCeti.nonempty_delineation_integerFamily_of_signInvariant_integerProjection`, `Finset.IsIrreducibleBasis`, `MvPolynomial.lazardValuation`, `MvPolynomial.lazardValuationReindex`, `MvPolynomial.taylor`, `Polynomial.resultant_deriv`, `Fin.snoc_tail_comp_rev`.
- **`Mathlib`**: multivariate and univariate polynomials (`MvPolynomial`, `Polynomial.resultant`, `Polynomial.discr`, `Polynomial.sylvester`), analytic functions (`AnalyticAt`, `AnalyticOnNhd`, `analyticOrderAt`), polynomial ideals (`Ideal.span`), and filter limits (`Filter`).

## Verification

```bash
lake build
lake exe module-system Papers.arxiv_2302_06814
lake exe axioms --module Papers.arxiv_2302_06814.PolyAlgorithm
lake exe runLinter --no-build
```
