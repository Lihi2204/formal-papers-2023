# Post Lie-Yamaguti Algebras, Relative Rota-Baxter Operators of Nonzero Weights, and Their Deformations (`arXiv:2304.06324v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jia Zhao, Senrong Xu, and Yu Qiao, *"Post Lie-Yamaguti algebras, relative Rota-Baxter operators of nonzero weights, and their deformations"* (`arXiv:2304.06324v1`, math.RA).

Every compiled definition, example, remark, lemma, proposition, theorem, and corollary in `main.tex` is formalized on canonical algebraic and differential-geometric carriers from `Mathlib`, `TauCeti`, and `PaperLib` inside `namespace Papers.arxiv_2304_06324`, together with concrete non-degenerate witnesses and formal counterexamples and repairs for seven localized source discrepancies documented in [`## Formalization Notes`](#formalization-notes).

## Source & Attribution

- **Title**: *Post Lie-Yamaguti algebras, relative Rota-Baxter operators of nonzero weights, and their deformations*
- **Author(s)**: Jia Zhao, Senrong Xu, Yu Qiao
- **Copyright**: Copyright © 2023 Jia Zhao, Senrong Xu, Yu Qiao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2304.06324v1 (`arXiv:2304.06324v1`); arXiv math.RA (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

### Paper modules (`Papers.arxiv_2304_06324`)

- `Papers/arxiv_2304_06324/Basic.lean`: Lie–Yamaguti algebras, Lie-algebra and Lie-triple-system bridges, representations, Yamaguti cohomology, actions, relative Rota–Baxter operators of weight `1`, semidirect products, graph characterizations, Nijenhuis lifts, and projections onto abelian subalgebras including the 4-dimensional non-Lie example (Sections 2–3).
- `Papers/arxiv_2304_06324/Nomizu.lean`: Repaired Nomizu affine-connection Lie–Yamaguti algebra on smooth vector fields with parallel torsion (`∇T = 0`) and parallel curvature (`∇R = 0`), plus a non-degenerate closed-manifold witness on the round `2`-sphere `S²` (Section 2, Example 2.3).
- `Papers/arxiv_2304_06324/PostLieYamaguti.lean`: Post-Lie–Yamaguti algebras, bundled pre-Lie–Yamaguti algebras and their equivalence with abelian-underlying post-Lie–Yamaguti algebras, homomorphisms/isomorphisms, sub-adjacent Lie–Yamaguti algebras, descent from relative Rota–Baxter operators, functoriality, and 4-dimensional witnesses (Section 4).
- `Papers/arxiv_2304_06324/Cohomology.lean`: Induced representation `(ρ_T, μ_T)` and operator `D_T`, degree-`0` coboundary `δ(x, y)`, cochain complex `(ℭ_T^n(h, g), ∂_T)`, cocycle characterizations, and cohomology `H_T^n(h, g)` (Section 5.1).
- `Papers/arxiv_2304_06324/CohomologyFunctor.lean`: Functoriality of induced representations, cochain maps, and cohomology maps/equivalences for morphisms of relative Rota–Baxter operators, together with concrete 4-dimensional witnesses (Section 5.1).
- `Papers/arxiv_2304_06324/Deformations.lean`: Tensor base change `BaseChangeYamaguti` (`S ⊗_R G`), relative Rota–Baxter defects, and truncated polynomial rings `TruncPoly R n = R[X]/(X^(n+1))` with Cauchy-convolution formulas (Section 5.2).
- `Papers/arxiv_2304_06324/LinearDeformations.lean`: Linear deformations `T + t 𝔗`, `1`-cocycle deduction, equivalence, triviality, and cohomological invariance in `H_T^1` (Section 5.2.1).
- `Papers/arxiv_2304_06324/HigherDeformations.lean`: Order-`n` deformations, extendability, repaired obstruction `2`-cochain `(Ob_I^T, Ob_II^T)`, `2`-cocycle proof via the degree-`(n + 1)` Bianchi identity, and obstruction-class characterization in `H_T^2` (Section 5.2.2).
- `Papers/arxiv_2304_06324/FormalDeformations.lean`: Formal power-series base change `G⟦t⟧`, formal deformations, equivalence with compatible order-`n` deformations, inductive extendability when `H_T^2 = 0`, and a nontrivial 4-dimensional witness (Section 5.2.2).
- `Papers/arxiv_2304_06324/Errata.lean`: Concrete counterexamples on canonical carriers over `ℝ` and `ℚ` for all seven compiled-source discrepancies noted below.

### Reusable library modules (`PaperLib`)

General, paper-independent algebraic infrastructure imported from `PaperLib`:

- `PaperLib.Algebra.NonAssociative.LieYamaguti.Basic`, `BasicExt`, `Representation`, `Ideal`, `Cohomology`, `Bridges`, `RelativeRotaBaxter`, and `PostLieYamaguti`: Lie–Yamaguti algebras, representations, ideals/center/derived ideal, Yamaguti cochain complex `(C^p(g, V), δ)`, Lie-algebra and Lie-triple-system bridges, `LieYamaguti.FourDimNonLie`, actions, semidirect products, relative Rota–Baxter operators, Nijenhuis operators, and post-Lie–Yamaguti algebras.
- `PaperLib.Algebra.Lie.Frobenius.Deformation`: `FormalSeriesModule R G` infrastructure used for formal power-series base change `G⟦t⟧`.

## Source Correspondence

*(Compiled theorem/example numbering reflects `main.tex` with `\emptycomment{...}` blocks omitted, as defined by `\newcommand{\emptycomment}[1]{}` at `main.tex:76`.)*

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2304_06324` |
|---|---|
| Sec. 2: Def. 2.1 (`L425`), Ex. 2.2 (`L436`) | `ly1_cyclic`–`ly4_fundamental`, `lieNestedYamaguti_satisfies_axioms` (`Basic.lean`) |
| Sec. 2: Ex. 2.3 (`L445`, Nomizu affine connection) | `nomizuLieYamaguti`, `nomizuVectorField_lieYamagutiAlgebra`, `sphereNomizuLieYamaguti_triple_ne_zero` (`Nomizu.lean`) |
| Sec. 2: Def. 2.4 (`L467`), Rem. 2.5 (`L483`), Lem. 2.6 (`L488`), Ex. 2.7 (`L497`), semidirect rep (`L511`, `\emptycomment`) | `lieYamagutiRep_defining_identities`, `isLTSRep_def`, `isLieYamagutiRep_zero_rho_iff_isLTSRep`, `derivOp_bracket_cyclic_eq`, `derivOp_triple_add_eq`, `theta_triple_left_eq`, `adjoint_representation_formulas`, `semidirectRep_brackets` (`Basic.lean`) |
| Sec. 2: Prop. 2.8 (`L568`), Def. 2.9 (`L580`) | `yamaguti_coboundary_sq_one`, `yamaguti_coboundary_sq_ge_two`, `mem_yamaguti_cocycles_iff`, `mem_yamaguti_coboundaries_iff` (`Basic.lean`) |
| Sec. 3: Center & derived ideal (`L591–593`), Def. 3.1 (`L596`), Def. 3.2 (`L624`), Def. 3.3 (`L635`), Def. 3.4 (`L645`), Prop. 3.5 (`L657`) | `center_mem_iff`, `derived_eq_sup_span`, `lieYamagutiAction_defining_conditions`, `lieYamagutiAction_derivOp_properties`, `isRelativeRotaBaxterOp_one_iff`, `exists_rboEquiv_iff_bijective`, `rboHom_map_derivOp` (`Basic.lean`) |
| Sec. 3: Prop. 3.6 (`L666`), Thm. 3.7 (`L678`), Prop. 3.8 (`L710`), Prop. 3.9 (`L749`), Ex. 3.10 (`L769`) | `semidirectLieYamaguti_brackets`, `isRelativeRotaBaxterOp_one_iff_graph_subalgebra`, `isRelativeRotaBaxterOp_one_iff_isNijenhuisOp_repairedLift`, `isRelativeRotaBaxterOp_one_iff_isNijenhuisOp_positiveLift_of_isAbelian`, `isRelativeRotaBaxterOp_projection_of_isCompl`, `fourDimProjectionRBO_isRelativeRotaBaxterOp`, `fourDimAltProjectionRBO_isRelativeRotaBaxterOp` (`Basic.lean`) |
| Sec. 4: Def. 4.1 (`L787`), Rem. 4.2 (`L809`), Def. 4.3 (`L813`) | `postLieYamaguti_auxiliary_operations`, `postLieYamaguti_defining_identities`, `PreLieYamagutiAlgebra`, `abelianPostAlgebraEquivPreLie`, `isAbelianPostAlgebraEquivSigmaPreLie`, `repRBOZeroPreLieYamaguti`, `postHom_characterization`, `postHom_bijective_iff_exists_equiv` (`PostLieYamaguti.lean`) |
| Sec. 4: Thm. 4.4 (`L822`), Cor. 4.5 (`L870`), Thm. 4.6 (`L876`), Cor. 4.7 (`L909`), Prop. 4.8 (`L919`) | `subAdjacent_structure_and_rbo`, `subAdjacentHom_functorial`, `subAdjacentEquiv_functorial`, `rbo_induces_postLieYamaguti`, `descent_structure_and_hom`, `rboHom_toPostHom_and_toDescentHom`, `rboEquiv_toPostEquiv_and_toDescentEquiv` (`PostLieYamaguti.lean`) |
| Sec. 5.1: Lem. 5.1 (`L952`), Prop. 5.2 (`L983`), Rem. 5.3 (`L1024`), Prop. 5.4 (`L1035`), Def. 5.5 (`L1079`) | `rboRho`, `rboMu`, `rboDT`, `rboRep`, `rboZeroCoboundary`, `rboCoboundary`, `rboCocycles`, `rboCoboundaries`, `RBOCohomology`, `rboCohomologySuccSuccEquiv` (`Cohomology.lean`) |
| Sec. 5.1: Prop. 5.6 (`L1087`), Thm. 5.7 (`L1140`) | `rboHomToRepHom`, `rboHom_descent_and_rep_intertwine`, `rboCochainMap`, `rboCoboundary_comp_rboCochainMap`, `rboCohomologyMap`, `rboCohomologyEquiv` (`CohomologyFunctor.lean`) |
| Sec. 5.2.1: Def. 5.8 (`L1186`), Def. 5.9 (`L1192`), Thm. 5.10 (`L1225`) | `GeneratesLinearDeformation`, `GeneratesPolyLinearDeformation`, `generatesLinearDeformation_mem_cocycles`, `LinearDeformationEquiv`, `IsTrivialLinearDeformation`, `linearDeformationEquiv_cohomology_eq`, `isTrivialLinearDeformation_cohomology_eq_zero` (`LinearDeformations.lean`) |
| Sec. 5.2.2: Def. 5.11 (`L1232`), Rem. 5.12 (`L1241`), Def. 5.13 (`L1245`), Thm. 5.14 (`L1250`), Def. 5.15 (`L1301`), Cor. 5.16 (`L1305`) | `IsOrderNDeformation`, `isOrderNDeformation_iff_antidiagonal`, `IsExtendableOrderNDeformation`, `obstructionCochain`, `obstructionCochain_mem_cocycles`, `obstructionClass`, `isExtendableOrderNDeformation_iff_obstructionClass_eq_zero` (`HigherDeformations.lean`); `IsFormalDeformation`, `exists_formalDeformation_of_subsingleton_cohomology_two` (`FormalDeformations.lean`) |

## Formalization Notes

During formalization of `arXiv:2304.06324v1` (`main.tex`), seven localized discrepancies were identified in the compiled source. For each item below, a formal counterexample to the literal statement is proved on canonical carriers in `Papers/arxiv_2304_06324/Errata.lean`, and the sharp repaired statement together with all dependent results is proved in the main modules.

1. **Nomizu affine-connection example (`main.tex:445–453`, Example 2.3)**:
   The source states that `[X, Y] = -T(X, Y)` and `{X, Y, Z} = -R(X, Y) Z` define a Lie–Yamaguti algebra on vector fields of a closed manifold with an affine connection, omitting Nomizu's hypotheses of parallel torsion (`∇T = 0`) and parallel curvature (`∇R = 0`).
   - *Counterexample*: `Papers.arxiv_2304_06324.erratum_nomizu_closed_manifold_not_ly_one` constructs a smooth affine connection on the compact boundaryless `3`-sphere `S³` whose Nomizu brackets fail `(LY1)`.
   - *Repair*: `Papers.arxiv_2304_06324.nomizuLieYamaguti` and `Papers.arxiv_2304_06324.nomizuVectorField_lieYamagutiAlgebra` prove the Lie–Yamaguti structure under `HasParallelTorsion` and `HasParallelCurvature`, with a non-degenerate closed-manifold witness on `S²` (`sphereNomizuLieYamaguti_triple_ne_zero`).

2. **Center definition and action `D(x, y) u` (`main.tex:592, 607`, Section 3)**:
   Line 592 defines the center `C(g)` with a union (`∪`) between the binary/first-slot condition and the third-slot ternary condition instead of an intersection (`∩`), and line 607 writes `D(x, y) u ∈ C(g)` instead of `C(h)`.
   - *Counterexample*: `Papers.arxiv_2304_06324.erratum_center_union_not_central_and_semidirect_not_ly_two` exhibits a 4-dimensional Lie triple system over `ℚ` where the union set contains a non-central element and a representation landing in it breaks `(LY2)` on the semidirect product formula (`Prop. 3.6`, `main.tex:666–673`).
   - *Repair*: `LieYamaguti.Algebra.center` and `Papers.arxiv_2304_06324.center_mem_iff` use the intersection of all binary and ternary annihilation conditions, and `lieYamagutiAction_derivOp_properties` proves `act.derivOp x y u ∈ LYH.center`.

3. **Derived ideal, projection onto an abelian subalgebra, and 4-dimensional example (`main.tex:593, 749–782`, Proposition 3.9 & Example 3.10)**:
   - Line 593 writes `g^1 = [g, g] ∩ {g, g, g}` instead of `[g, g] + {g, g, g}`: `Papers.arxiv_2304_06324.erratum_derived_intersection_eq_bot_of_heisenberg` shows the intersection vanishes on the non-abelian 3-dimensional Heisenberg Lie algebra over `ℚ`.
   - Proposition 3.9 (`main.tex:749–751`) states that if `g = t ⊕ s` with `s` an abelian subalgebra and `g^1 ∩ s = {0}`, then projection onto `s` along `t` is a weight-`1` relative Rota–Baxter operator, omitting the inclusion `g^1 ⊆ t`: `Papers.arxiv_2304_06324.erratum_projection_not_rbo_without_derived_le_complement` constructs a skewed complement `t` on `LieYamaguti.FourDimNonLie ℚ` satisfying `g^1 ∩ s = ⊥` whose projection fails the relative Rota–Baxter identity.
   - Example 3.10 (`main.tex:769–782`) takes `s = span {e₁, e₂}` on the 4-dimensional non-Lie Lie–Yamaguti algebra: `Papers.arxiv_2304_06324.erratum_example_four_dim_span_e1_e2_not_abelian_not_rbo` shows `span {e₁, e₂}` is neither abelian nor closed under `[·, ·]` (`[e₁, e₂] = 2e₄`), and coordinate projection onto it is not a relative Rota–Baxter operator.
   - *Repair*: `LieYamaguti.Algebra.derived` uses `[g, g] ⊔ {g, g, g}`; `Papers.arxiv_2304_06324.isRelativeRotaBaxterOp_projection_of_isCompl` adds `LY.derived.toSubmodule ≤ T_sub`; and `fourDimProjectionRBO_isRelativeRotaBaxterOp` / `fourDimAltProjectionRBO_isRelativeRotaBaxterOp` establish the repaired 4-dimensional projections onto the abelian subalgebras `span {e₁, e₃}` and `span {e₂, e₃}`.

4. **Block-matrix Nijenhuis lift sign (`main.tex:710–747`, Proposition 3.8)**:
   Proposition 3.8 writes the lifted operator on `g ⋉ h` as `[[Id, T], [0, 0]]`, dropping a minus sign on `-T [u, v]_h` in line 734 when `h` is non-abelian.
   - *Counterexample*: `Papers.arxiv_2304_06324.erratum_positive_nijenhuis_lift_not_nijenhuis` shows that for the trivial action on `aff(1, ℚ)` with `T = id`, the positive lift `[[Id, T], [0, 0]]` fails the Nijenhuis binary bracket identity.
   - *Repair*: `Papers.arxiv_2304_06324.isRelativeRotaBaxterOp_one_iff_isNijenhuisOp_repairedLift` proves the exact equivalence for the signed lift `[[-Id, T], [0, 0]]` in full generality, and `isRelativeRotaBaxterOp_one_iff_isNijenhuisOp_positiveLift_of_isAbelian` recovers `[[Id, T], [0, 0]]` when `h` is abelian.

5. **Post-Lie–Yamaguti axioms and Proposition 5.6 display (`main.tex:793–795, 1095`)**:
   - In Definition 4.1 (`main.tex:793–795`), the literal right-hand side of `(PLY4)` writes `{{x, w, z}, w, t}` instead of `{{x, y, z}, w, t}` and `{z, w, {x, y, t}_D}` instead of `{z, w, {x, y, t}}_D`, `(PLY5)` (`main.tex:794`) places the `_D` subscript on `{z, w, t}_D` instead of the outer bracket `{x, y, {z, w, t}}_D` (compare `main.tex:903`), and `(PLY6)` states centrality in `C(A)` only for `x * y`, omitting `{x, y, z} ∈ C(A)` (which is needed for Theorem 4.4).
   - *Counterexamples*: `Papers.arxiv_2304_06324.erratum_rbo_post_lie_yamaguti_not_literal_ply4` refutes literal `(PLY4)` on a weight-`1` relative Rota–Baxter post-Lie–Yamaguti algebra over `ℚ`, and `Papers.arxiv_2304_06324.erratum_missing_postTriple_central_breaks_subadjacent_and_action` shows that omitting `{x, y, z} ∈ C(A)` breaks both the induced action and `(LY3)` on the sub-adjacent algebra.
   - *Repair*: `LieYamaguti.PostAlgebra` and `Papers/arxiv_2304_06324/PostLieYamaguti.lean` use the repaired axioms `(PLY1)`–`(PLY8)`, and `Papers/arxiv_2304_06324/CohomologyFunctor.lean` uses `μ_T` in place of the display typo `ρ_T` at `main.tex:1095` (matching lines 1100 and 1124).

6. **Cohomology degree for linear deformations (`main.tex:1190, 1220, 1225–1227`, Theorem 5.10)**:
   Lines 1190 and 1226 refer to `𝔗` as a `2`-cocycle and state that equivalent linear deformations represent the same class in `H_T^2(h, g)`, whereas the abstract (`main.tex:376`) states `H_T^1`, `𝔗 ∈ Hom(h, g) ≃ ℭ_T^1(h, g)`, and `main.tex:1220` places `𝔗₂ - 𝔗₁` in the image of `∂^0`.
   - *Counterexample*: `Papers.arxiv_2304_06324.erratum_linear_deformations_inequivalent_with_zero_second_cohomology` exhibits `H_T^2 = 0` (`Subsingleton`) on the 1-dimensional abelian Lie–Yamaguti algebra over `ℚ` while `0` and `id` generate inequivalent linear deformations with distinct classes in `H_T^1`.
   - *Repair*: `Papers.arxiv_2304_06324.generatesLinearDeformation_mem_cocycles`, `linearDeformationEquiv_cohomology_eq`, and `isTrivialLinearDeformation_cohomology_eq_zero` formalize Section 5.2.1 in degree `1` (`H_T^1`).

7. **Higher-order obstruction ternary summation range (`main.tex:1250–1257`, Theorem 5.14)**:
   Line 1254 writes the ternary obstruction `Ob_II^T` with `i, j, k ≥ 1` and `i + j + k = n + 1`, which drops terms with a zero index (including all terms when `n = 1`).
   - *Counterexample*: `Papers.arxiv_2304_06324.erratum_literal_obstruction_vanishes_on_unextendable_order_one` constructs an order-`1` deformation over `ℚ` that admits no order-`2` extension yet has zero literal obstruction `(Ob_I^T, Ob_II^T) = (0, 0)`.
   - *Repair*: `Papers.arxiv_2304_06324.obstructionTernary`, `obstructionCochain_mem_cocycles`, and `isExtendableOrderNDeformation_iff_obstructionClass_eq_zero` sum over `0 ≤ i, j, k ≤ n` with `i + j + k = n + 1` and recover Theorem 5.14 and Corollary 5.16 in full generality.
