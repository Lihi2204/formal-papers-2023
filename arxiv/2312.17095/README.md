# Formalization of *Topologies of open complemented subsets* (`arXiv:2312.17095v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The entries below record statements, implicit standing hypotheses, and typographical formula slips in `main.tex` (`arXiv:2312.17095v2`) that require adjustment under the stated assumptions. Each such item is paired with a compiling counterexample and an amended formalization inside `namespace Papers.arxiv_2312_17095`.

### Section 2 (`sec: setineq`)

1. **Proposition 2.11 (lines 1678–1686) — omitted inequality symmetry**:
   - **Original claim**: For sets $(X, =_X, \neq_X)$ and $(Y, =_Y, \neq_Y)$ with an extensional inequality and functions $f \colon X \to Y$, $g \colon Y \to X$ satisfying $g \dashv f$ (with $f$ or $g$ strongly extensional in parts (i)–(ii)), (i) $g$ is strongly extensional implies $f$ is an inequality-injection, and (ii) $g$ is an inequality-injection implies $f$ is strongly extensional.
   - **Counterexample**: When neither $X$ nor $Y$ satisfies symmetry ($\mathrm{Ineq}_4$, `IsSymmIneq`), parts (i) and (ii) fail on `Fin 3` (`not_leftIneqAdjoint_preserves_isIneqInj_without_symm` and `not_leftIneqAdjoint_preserves_isStronglyExtensional_without_symm` in `SetIneq.lean`).
   - **Formalization**: Assuming symmetry on one side (`IsSymmIneq Y` or `IsSymmIneq X`) restores all four implications of Proposition 2.11 (`SetIneq.lean`).
2. **Remark after Proposition 2.11 (line 1690) — omitted strong extensionality for two-sided inverses**:
   - **Original claim**: If $g$ is a two-sided inverse of $f$, then $g \dashv f$ in $(\mathrm{SetExtIneq}, \mathrm{StrExtFun})$ / $(\mathrm{SetExtIneq}, \mathrm{Fun})$.
   - **Counterexample**: On `Fin 2` equipped with the empty extensional inequality (`fun _ _ ↦ False`), a strongly extensional map `f` can have a non-strongly-extensional two-sided inverse `g` with `¬ g.IsLeftIneqAdjoint f` (`not_isInverse_imp_isLeftIneqAdjoint_without_strongExt` in `Categories.lean`), and a morphism in `(SetExtIneq, Inv)` (`exists_setExtIneqInv_mor_without_adjoint`, universe-polymorphic in `u`) can be strongly extensional and two-sided invertible yet admit no left inequality-adjoint at all.
   - **Formalization**: Strong extensionality of both $f$ and $g$ (equivalently, $f$ being a strongly extensional inequality-injection) yields $g \dashv f$.

### Section 3 (`sec: sub`)

1. **Proposition 3.4(xvii) (lines 1880–1881) — empty collections in embedding images**:
   - **Original claim**: If $f \colon X \hookrightarrow Y$ is an embedding, then $f(\bigcap \mathcal{G}) =_{\mathcal{E}(Y)} \bigcap f(\mathcal{G})$ for an arbitrary collection $\mathcal{G}$ on $X$.
   - **Counterexample**: When $\mathcal{G}$ is empty and $f$ is not surjective (e.g. `Bool.true` from `Unit` to `Bool`), $\mathrm{LHS} = f(X)$ whereas $\mathrm{RHS} = Y$ (`not_image_sInter_of_empty_without_surjection` in `ExtSubset.lean`).
   - **Formalization**: Holds whenever $\mathcal{G}$ is inhabited (`ExtSubset.image_sInter_of_isEmbedding`) or via $f(X) \cap \bigcap f(\mathcal{G})$ (`ExtSubset.image_sInter_eq_inter_image_univ_of_isEmbedding`).
2. **Propositions 3.5(v)–(vi) (lines 1910–1912) and 3.7(vi), (viii) (lines 2019, 2023) — omitted symmetry and cotransitivity**:
   - **Counterexamples**: Without `IsSymmIneq`, $A \subseteq B^{\neq_X} \leftrightarrow B \subseteq A^{\neq_X}$, $A \subseteq (A^{\neq_X})^{\neq_X}$, and $1$-tightness implying left-cotightness fail on `Bool` (`not_le_ineqCompl_symm_without_symm`, `not_le_double_ineqCompl_without_symm`, `not_isOneTight_imp_isLeftCotight_without_symm` in `ExtSubset.lean`); without cotransitivity (`IsCotransIneq`), $\neq_X$-stability implying left-cotightness fails on `Fin 3` (`not_isIneqStable_imp_isLeftCotight_without_cotrans`).
   - **Formalization**: Adding `[IsSymmIneq X]` and `[IsApartness X]` as appropriate restores all implications (`ExtSubset.lean`).
3. **Typographical slips**: Proposition 3.4(xii)–(xiii) (lines 1870, 1872) write $A \cap D$ for $A \times D$ (`ExtSubset.prod_inter`, `ExtSubset.prod_sdiff`); Proposition 3.5(vii) (line 1914) writes $C^{\neq_X}$ for $C^{\neq_Y}$.

### Section 4 (`sec: comp`)

1. **Definition 4.8 (lines 2273–2282) — missing join identity $0 \vee a =_A a$ and duplicate label**:
   - **Original claim**: Axioms $(\mathrm{swapa}_1)$–$(\mathrm{swapa}_8)$ (with $(\mathrm{swapa}_5)$ duplicated and $(\mathrm{swapa}_6)$ skipped) define a swap algebra whose total elements satisfy the Boolean identities.
   - **Counterexample**: The exact printed axioms (`RawSwapAlgebra`), even satisfying both Type (I) and Type (II), admit a model on `Bool × Bool` with no total elements (`exists_rawSwapAlgebra_typeI_typeII_no_total` in `SwapAlgebra.lean`). Also line 2261 writes $(\mathrm{swapa}_{\mathrm{II}})$ where $(\mathrm{swapa}_{\mathrm{I}})$ is intended (`exists_typeI_not_typeII`, `exists_typeII_not_typeI`).
   - **Formalization**: Adding `zero_sup : 0 ∨ a =_A a` (`SwapAlgebra`) yields all derived algebraic identities and the Boolean algebra structure on total elements (`SwapAlgebra.TotalQuot`).
2. **Definitions 4.1 (lines 2097–2101) & 4.3 (lines 2147, 2154, 2159) — omitted symmetry and complement slip**:
   - **Counterexamples**: Without `IsSymmIneq`, $\boldsymbol{\mu}(A)$ disjointness, complement disjointness, $1$-tightness equivalence, and $A^1$ $1$-tightness fail (`not_toCompSubset_disj_without_symm`, `not_compl_disj_without_symm`, `not_isOneTight_iff_pos_without_symm`, `not_pos_isOneTight_imp_isOneTight` in `ComplementedSubset.lean`). Line 2159 writes $(X, \emptyset_X) - \mathbf{A} = \mathbf{A}$ instead of $-\mathbf{A}$ (`not_top_sdiff_eq_self`, `top_sdiff_eq_compl`).
3. **Propositions 4.10(viii) (lines 2405–2407) & 4.13(iii) (line 2520)**:
   - **Counterexamples**: Empty collection image without surjectivity (`not_image_sUnion_of_empty_without_surjection`, `not_compSubset_image_sInter_of_empty_without_surjection`) and product set-difference equality without totality of $\mathbf{A}$ (`not_prod_sdiff_eq_without_isTotal` in `ComplementedSubset.lean`).
   - **Formalization**: Proved for inhabited collections / surjective $f$ and total $\mathbf{A}$ (`IsTotal.prod_sdiff`).

### Section 5 (`sec: cp`)

1. **Proposition 5.3(i) (line 2690) and line 2698 — omitted inhabitedness**:
   - **Counterexamples**: On canonical `Bool`, $(\emptyset, \emptyset)$ and $(\emptyset, \{\mathrm{true}\})$ agree on all complemented points yet differ (`not_le_iff_forall_pointSet_le_of_empty`, `not_eq_iff_forall_pointSet_le_of_empty` in `ComplementedPoint.lean`). Similarly Proposition 5.7(i)–(ii) (lines 2747, 2751) fail on empty subsets/collections (`not_eq_sUnion_pointIn_of_empty`, `not_pointAt_iUnion_of_empty`, `not_pointAt_iInter_of_empty`, `not_pointAt_sUnion_of_empty`, `not_pointAt_sInter_of_empty`).
   - **Formalization**: Inhabitedness (`IsInhabited`) or $\neg\varepsilon$-inclusion restores both propositions.
2. **Definition 5.6 (line 2728) — `Point(X)` vs. `cPoint(X)` in complemented disjointness**:
   - **Counterexample**: Quantifying `(x, P) ¬ε A ∨ (x, P) ¬ε B` over all `(x, P) ∈ Point(X)` (`LiteralDisj`) fails even for canonical points `canonPoint false` and `canonPoint true` on `Bool` (`not_literalDisj_canonPoints` in `ComplementedPoint.lean`; see also `not_exists_literalDisj_discrete_bool` in `WeakTopology.lean`).
   - **Formalization**: Defining disjointness via `cPoint(X)` (`CompSubset.CanonDisj`) is equivalent to $\forall x \in X, x \in A^0 \vee x \in B^0$ and implies $A^1 \mathbin{\between\!\!\!/} B^1$.
3. **Propositions 5.9 (lines 2812–2819), 5.10 (lines 2825–2834), and 5.13(iii) (line 2883)**:
   - **Counterexamples**: Proposition 5.9 fails without symmetry (`not_isLeftIneqAdjoint_iff_inversesPoints_without_symm`); Proposition 5.10 `(ii) → (i)` fails on empty `X` or non-cotransitive spaces (`not_isIneqInj_imp_leftRetract_of_empty`, `not_isIneqInj_imp_leftRetract_without_cotrans_codomain`, `not_isIneqInj_imp_leftRetract_without_cotrans_domain`, `not_compPointImage_le_compl_image_imp_le_compl_without_isEmbedding`); Proposition 5.13(iii) writes $\mathbf{A} \subseteq \bigcup \mathrm{cPoint}(\mathbf{A})$ backwards (`not_le_sUnion_canonPointIn`).
   - **Formalization**: Proved $\bigcup \mathrm{cPoint}(\mathbf{A}) \le \mathbf{A}$ unconditionally (`sUnion_canonPointIn_le`) and equality for $1$-tight $\mathbf{A}$ (`IsOneTight.eq_sUnion_canonPointIn`).

### Section 6 (`sec: metric`)

1. **Section 6 metric-topology definition & ball-modulus remark (lines 3052–3101)**:
   - **Counterexamples**: Uncentered base-moduli on `ℝ` (`β(y) = B(0, 1)`) have radius `1`, which is not an openness modulus (`not_isOpenModulus_radius_of_baseModulus_real` in `MetricTopology.lean`), and on `[0, 1]` distinct radii produce equal balls (`not_unique_radius_metricBall_unitInterval`, `not_injective_toBaseModulus_unitInterval`). Also line 3052 has a notation typo $\beta_{\mathbf{B}(x,\epsilon)}(y) \subseteq \mathbf{B}(x,\epsilon)$ for $\beta_{\mathbf{G}}(y) \subseteq \mathbf{G}$, line 3002 (Proposition 6.5) writes "finite unions" where the proof establishes binary intersections, and lines 3187–3190 (Proposition 6.12(iv)) invert `<` for `≥` in the proof.
   - **Formalization**: Extracted centered radius $\epsilon' - d(x', y)$ in `CompSubset.BaseModulus.toOpenMod` (`MetricTopology.lean`) and formalized centered base-modulus equivalence on `ℝ`.

### Section 7 (`sec: metriccont`)

1. **Remark 7.4 (lines 3307–3322) — well-definedness and centering of ball maps**:
   - **Counterexamples**: On `[0, 1]`, $B(f x, \epsilon) \mapsto B(x, \omega_{f, x}(\epsilon))$ is not well-defined as a ball map (`not_wellDefined_ballMap_unitInterval` in `MetricContinuityDefs.lean`), while on `ℝ`, uncentered ball maps need not extract valid pointwise/uniform continuity moduli (`not_pointwiseCont_radius_of_ballMap_real`, `not_wellDefined_unifBallMap_real`, `not_uniformCont_radius_of_ballMap_real`).
   - **Formalization**: Parameterized equivalence on centered ball maps (`isPointwiseContMod_iff_centeredBallMap`, `isUniformContMod_iff_centeredBallMap`).
2. **Line 3398, Proposition 7.7(ii), Remark 7.8, Proposition 7.11**:
   - **Counterexamples**: Omitting ball-coherence `(*)` refutes Proposition 7.7(ii) and Proposition 7.11(ii) for `f = id` on `ℝ` (`not_preimage_modulusOfPullback_without_isBallCoherent_real`, `not_preimageUnif_without_isBallCoherent_real` in `MetricContinuity.lean`); omitting uniform ball-constancy refutes Proposition 7.11(ii) (`not_preimageUnif_without_isUniformBallConstant_real`); Remark 7.8(i)–(ii) fail for `f(x) = 2x` and non-monotone moduli on `ℝ` (`not_rem_pcont4_i_real`, `not_rem_pcont4_ii_real`); Proposition 7.11(i) fails on `Empty` (`not_ucont3_i_empty`).
   - **Formalization**: Exact hypotheses (`IsBallCoherent`, `IsUniformBallConstant`, `Nonempty X`, monotone modulus, `opPull_topSubset`) give complete characterizations.

### Section 8 (`sec: cstop`)

1. **Proposition 8.10 proof (line 3767) — empty-index relative complement identity**:
   - **Counterexample**: For $I = \emptyset$ and $A = (-1, 1) \subsetneq \mathbb{R}$, $A \cap \bigcap_{i \in I} G(i)^0 = A$ whereas $\bigcap_{i \in I} (A \cap G(i)^0) = \mathbb{R}$ (`not_relCompColl_iUnion_empty_real` in `GeneralTopology.lean`).
   - **Formalization**: Formalized both inhabited-index ambient union closure (`CSTopology.iUnion_mem_relCompColl`) and unconditional subtype relative topology (`CSTopology.restrict`). Line 3723 (the homeomorphism definition in Section 8) writes $\mathbf{G} \in -\boldsymbol{\mathcal{T}}$ for $\mathbf{F} \in -\boldsymbol{\mathcal{T}}$.

### Section 9 (`sec: csbtop`)

1. **Section 9 base-inequality remark (line 3862) & base-equality/inequality definition**:
   - **Counterexamples**: Line 3862 writes $x =_X x'$ in the conclusion instead of $x \neq_X x'$ (`not_baseIneq_imp_equiv_real` in `BaseTopologyDefs.lean`) and requires `[IsSymmIneq X]` (`not_baseIneq_imp_ineq_without_symm`). Extensionality of $\neq_{\mathcal{B}}$ wrt $=_{\mathcal{B}}$ fails on `ℝ` without $1$-tightness (`not_isExtIneq_baseInducedIneq_real`).
2. **Section 9 metric-base, pullback-modulus, and relative-base remarks (lines 3905, 3934–3966), Line 3955, and Proposition 9.9(iv) (line 3998)**:
   - **Counterexamples**: Metric ball intersection (line 3905) depends on ball presentation on `[0, 1]` (`not_wellDefined_metricBallInter_unitInterval`), and the pullback-modulus remark (lines 3934–3954) requires monotone $\omega$ (`not_rem_pcont5_without_monotone_real`) while $f^{-1}(B(y, \epsilon))$ need not lie in `B(X)` (`exists_preimage_metricBall_notMem_metricBallSet_real` in `BaseTopologyDefs.lean`). In `BaseTopology.lean`, `IsCoveringInter` fails on `CSBase.restrict` on `Bool` (`not_isCoveringInter_restrict_bool`), ambient `relβInter` depends on representative on `ℝ` (`not_wellDefined_relRestrict_βInter_real`), and `CSBase.OpenMod.ofBase ℬ B` fails `IsCovering` for $B = (\emptyset, \emptyset)$ (`not_isCovering_ofBase_empty_bool`).

### Section 10 (`sec: csbcont`)

1. **Definition 10.1 (line 4032) & Proposition 10.2(ii), (iii), (v) (lines 4097–4115)**:
   - **Counterexamples**: Quantifying pointwise `csb`-continuity only over basic $H \in \mathcal{C}$ (`IsCSBPointwiseContOnBase`) fails closure under composition on `(ℝ, CSBase.ofMetric ℝ)` (`not_comp_isCSBPointwiseContOnBase_real` in `BaseContinuity.lean`); Proposition 10.2(ii) fails for general `(f, op_f)` without pointwise `csb`-continuity (`not_csbpcont1_ii_without_pointwise_real`); Proposition 10.2(iii) fails for $f(x) = 2x$ on `ℝ` (`not_csbpcont1_iii_real`); Proposition 10.2(v) fails for non-monotone continuity moduli on `ℝ` (`not_csbpcont1_v_real`).
   - **Formalization**: Quantifying over all open pairs `(H, op_H)` with `op_H : 𝒞.OpenMod H` restores composition closure, and `exists_isCSBPointwiseContMod_iff_isBaseCoherent`, `mod_βX_eq_iff_opPull_topSubset`, and `mod_inter_eq_iff_opPull_inter` give exact characterizations.

### Section 11 (`sec: csbprod`)

1. **Closing remark of Section 11a (line 4230) — missing intersection closure for binary products in `(csbTop, csbUnifCont)` with uniform `β_X`**:
   - **Original claim**: Adjoining $(X, \emptyset_X)$ to obtain a uniform base-modulus $\beta_X$ suffices to obtain binary products in the corresponding category with uniformly `csb`-continuous maps (`CSBUnifTopCat`).
   - **Counterexamples**: On `Fin 4` with a covering uniform base, the diagonal $x \mapsto (x, x)$ has no `CSBUniformContFun ℬ (ℬ.prod ℬ)` lift (`not_uniformCont_diag_fin4` in `ProductTopology.lean`). More generally, `CSBUnifTopCat.{u}` lacks binary products in every universe `u` for *any* candidate product base (`not_hasBinaryProducts_csbUnifTopCat`).
   - **Formalization**: Closing bases under binary intersections (`CSBase.IsInterClosed`) repairs the pairing (`CSBUniformContFun.prodMk`) and yields categorical binary products (`CSBUnifTopInterCat.instHasBinaryProducts`).
2. **Section 11b weak-topology proposition (lines 4230–4248)**:
   - Line 4236 writes $\boldsymbol{\mathcal{T}}_{\boldsymbol{\mathcal{B}}_{i_k}}$ for $\boldsymbol{\mathcal{T}}_{\boldsymbol{\mathcal{C}}_{i_k}}$. Also, `(CSBase.weak 𝒞 f hf).toCSTopology` is the least **`csb`-topology** making every $f_i$ `cs`-continuous (`weak_toCSTopology_le_toCSTopology_iff` in `WeakTopology.lean`), whereas against an arbitrary `T : CSTopology X` without `1`-tightness `(CSBase.weak 𝒞 f hf).toCSTopology ≤ T` can fail (`not_weak_toCSTopology_le_of_isCSContinuous_bool`), and `IsCoveringInter` holds when every basic intersection is inhabited or co-total (`isCovering_weak_of_forall_isOneTight`).

## Source & Attribution

- **Title**: *Topologies of open complemented subsets*
- **Author(s)**: Iosif Petrakis
- **Copyright**: Copyright © 2023 Iosif Petrakis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2312.17095 (`arXiv:2312.17095v2`, submitted 28 December 2023); arXiv math.GN (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This Lean 4 formalization covers the mathematical definitions, constructions, propositions, theorems, and corollaries of the active compiled text of `main.tex` (Sections 2–12, lines 1408–4582 up to `\end{document}`, ignoring commented-out sections and post-`\end{document}` text), completely inside `namespace Papers.arxiv_2312_17095` and strictly under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`, zero `sorry`s, zero external axioms or conjectures).

Note on constructive-logic remarks in the source paper: Lean's ambient type theory is classical (`propext`, `Classical.choice`, `Quot.sound`). We preserve the Bishop-style setoid, inequality (`Ineq`), complemented-subset (`CompSubset`), and modulus-of-openness/continuity structures explicitly rather than collapsing setoid quotients or omitting moduli, and wherever an argument in the paper explicitly depends on constructive principles without classical choice or negationless `(MIN)` avoids `False.elim` on `Ineq.irrefl`, those hypotheses and counterexamples are proved directly over the explicit carrier structures. Statements in `arXiv:2312.17095v2` that fail mathematically under the paper's standing assumptions are accompanied by compiling counterexamples and exact `iff` / hypothesis-strengthened repairs in `## Formalization Notes`.

## Module Map

| Module | Source Coverage (`main.tex`) | Key Formalized Contents |
|:--- |:--- |:--- |
| `SetIneq.lean` | Sec. 2 (lines 1408–1718) | `Ineq`, `IsExtIneq`, `IsTightIneq`, `IsSymmIneq`, `IsCotransIneq`, `IsApartness`, `IsDiscreteIneq`, `SetoidFun`, `IsStronglyExtensional`, `IsIneqInj`, `IsLeftIneqAdjoint`, Propositions 2.8–2.11, `BSTFormula`, `SetIneqCat`, `SetExtIneqCat` |
| `Categories.lean` | Sec. 2 (Definition 2.12, lines 1690–1718) | 20 categories of functions, embeddings/surjections, strongly extensional injections/adjoints, and left/right/two-sided inverse maps between Bishop sets and sets with an inequality |
| `ExtSubset.lean` | Sec. 3 (lines 1719–2053) | `ExtSubset`, `ExtSubset.Disj`, `extEmpty`, `ineqCompl`, Propositions 3.4–3.7, metric open balls |
| `SwapAlgebra.lean` | Sec. 4 (Definition 4.8, lines 2236–2346) | `RawSwapAlgebra`, `SwapAlgebra` (adding `0 ∨ a = a`), Type I & Type II swap algebras, total-element Boolean algebra quotient `TotalQuot` |
| `ComplementedSubset.lean` | Sec. 4 (lines 2054–2590) | `CompSubset`, operations, `CompSubset.instSwapAlgebra`, inverse/direct images, `CompField`, products, Proposition 4.13 |
| `Distributivity.lean` | Sec. 4 (lines 2224–2235, 2299–2320) | Distributivity of `CompSubset`, De Morgan / complement identities, Proposition 4.16 |
| `ComplementedPoint.lean` | Sec. 5 (lines 2591–2935) | `CompSubset.compPoint`, `PointSet`, `CanonPointSet`, `canonPoint`, `CanonDisj`, `CompField.instSwapAlgebra`, Propositions 5.3–5.15 |
| `MetricTopology.lean` | Sec. 6 (lines 2936–3240) | `CompSubset.metricBall`, `IsMetricOpen`, `CompSubset.OpenMod`, `CompSubset.BaseModulus`, centered base-moduli equivalence on `ℝ`, Proposition 6.5–Proposition 6.12 |
| `MetricContinuityDefs.lean` | Sec. 7a (lines 3244–3323) | `PosReal`, `IsPointwiseContMod`, `PointwiseContFun`, `IsUniformContMod`, `UniformContFun`, categories `(Met, PointCont)` / `(Met, UnifCont)`, centered ball maps |
| `MetricContinuity.lean` | Sec. 7b (lines 3327–3583) | Openness-modulus pullbacks, `IsBallCoherent`, `IsUniformBallConstant`, Propositions 7.5–7.11 |
| `GeneralTopology.lean` | Sec. 8 (lines 3607–3793) | `CSTopology`, `CSSpace`, closed/clopen subsets, `IsCSContinuous`, `CSContFun`, relative subspaces, quotients & co-quotients |
| `BaseTopologyDefs.lean` | Sec. 9a (lines 3794–3954) | `BaseEq`, `BaseIneqAt`, `BaseIneq`, `SeparatesPoints`, `CoseparatesPoints`, `IsCotransBase`, `CSBase`, `IsCovering`, `CSBase.ofMetric` |
| `BaseTopology.lean` | Sec. 9b (lines 3955–4013) | `CSBase.restrict`, `CSBase.relBaseColl`, `CSBase.IsOpen`, `CSBase.OpenMod`, `CSBase.toCSTopology`, Myhill choice, `CSBOpenModPair`, Proposition 9.9 |
| `BaseContinuityDefs.lean` | Sec. 10a (lines 4014–4089) | `baseAt`, `baseOn`, `baseRange`, `CSBContFun`, `CSBPointwiseContFun`, `CSBUniformContFun`, `CSBSpace`, `CSBPointContCat`, `CSBUnifContCat`, faithful forgetful functors |
| `BaseContinuity.lean` | Sec. 10b (lines 4085–4120) | Base-inequality reflection / base-equality preservation, Proposition 10.2(i)–(v), `PointwiseContFun.toCSBPointwiseContFunReal`, strictness on `ℝ` |
| `ProductTopology.lean` | Sec. 11a (lines 4175–4231) | `CSBase.prod`, Proposition 11.2, binary products in `CSBSpace` & `CSBPointContCat`, `IsUniformTop`, `IsUniformBot`, `IsInterClosed`, Proposition 11.4, `CSBUnifTopInterCat.instHasBinaryProducts` |
| `WeakTopology.lean` | Sec. 11b & Sec. 12 item 7 (lines 4230–4251, 4330–4331) | `CSBase.weak`, `CSBase.weakBasic`, universal & initial-lift theorems, `(MIN)` `CSBase.weakOfInj`, `CSTopology.IsHausdorff`, `CSBase.IsHausdorff.coseparatesPoints` |
