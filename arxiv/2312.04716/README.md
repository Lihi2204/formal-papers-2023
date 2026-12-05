# From Yoneda to Topoi Morphisms (`arXiv:2312.04716v1`)

Lean 4 formalization of Eduardo J. Dubuc, *From Yoneda to Topoi morphisms* (`arXiv:2312.04716v1`).

## Source & Attribution

- **Title**: *From Yoneda to Topoi morphisms*
- **Author(s)**: Eduardo J. Dubuc
- **Copyright**: Copyright © 2023 Eduardo J. Dubuc (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2312.04716 (`arXiv:2312.04716v1`); arXiv math.CT (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and this `README.md` (including `## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview

The paper builds a self-contained chain of seven Yoneda-type equivalences and characterizations leading from the Yoneda lemma to the classification of geometric morphisms of Grothendieck topoi and the equivalence between flatness and left exactness on sites with finite limits:

1. **Yoneda I** (Section 3): Natural bijection $\mathrm{Nat}([-, C], F) \cong F(C)$ and full faithfulness of the Yoneda embedding $h : \mathcal{C} \to \mathcal{E}ns^{\mathcal{C}^{\mathrm{op}}}$.
2. **Yoneda II** (Section 4): Density of the Yoneda embedding — every presheaf $F$ is canonically the colimit of representables over its category of elements $\Gamma_F$, together with the covariant dual for functors $\mathcal{C} \to \mathcal{E}ns$.
3. **Yoneda III** (Section 5): For any cocomplete category $\mathcal{Z}$, precomposition with $h$ and cocontinuous extension $\widetilde{(-)}$ form an equivalence $[\mathcal{C}, \mathcal{Z}] \simeq \mathrm{Cont}[\mathcal{E}ns^{\mathcal{C}^{\mathrm{op}}}, \mathcal{Z}]$.
4. **Yoneda IV** (Section 6): Explicit right adjoint $h_p(Z) = [p(-), Z]$ for $\widetilde{p}$, giving an equivalence $[\mathcal{C}, \mathcal{Z}] \simeq \mathrm{LA}[\mathcal{E}ns^{\mathcal{C}^{\mathrm{op}}}, \mathcal{Z}]$.
5. **Yoneda V** (Section 7): Restriction to flat functors and exact left adjoints, $\mathrm{Flat}[\mathcal{C}, \mathcal{Z}] \simeq \mathrm{ELA}[\mathcal{E}ns^{\mathcal{C}^{\mathrm{op}}}, \mathcal{Z}]$, and via $\mathrm{TOP}[\mathcal{X}, \mathcal{Y}] = \mathrm{ELA}[\mathcal{Y}, \mathcal{X}]^{\mathrm{op}}$, the presheaf-topos classification $\mathrm{Flat}[\mathcal{C}, \mathcal{Z}]^{\mathrm{op}} \simeq \mathrm{TOP}[\mathcal{Z}, \mathcal{E}ns^{\mathcal{C}^{\mathrm{op}}}]$.
6. **Yoneda VI** (Section 9): For a site $\mathcal{C}$ and a Grothendieck topos $\mathcal{Z}$, $h_p(Z)$ is a sheaf for all $Z$ iff a flat functor $p$ is continuous, yielding the classification $\mathrm{ContFlat}[\mathcal{C}, \mathcal{Z}]^{\mathrm{op}} \simeq \mathrm{TOP}[\mathcal{Z}, \mathrm{Sh}(\mathcal{C})]$ (Diaconescu's theorem) and the canonical equivalence $\varepsilon : \mathcal{Z} \simeq \mathrm{Sh}(\mathcal{Z})$ for the canonical topology.
7. **Yoneda VII** (Section 10): If $\mathcal{C}$ has finite limits, a functor $p : \mathcal{C} \to \mathcal{Z}$ into a Grothendieck topos $\mathcal{Z}$ is flat if (and only if) it preserves finite limits, proved first for $\mathcal{Z} = \mathcal{E}ns$ via filtered colimits of representables and then for an arbitrary Grothendieck topos via $\mathcal{Z} \simeq \mathrm{Sh}(\mathcal{Z})$.

## Module Map

All declarations live inside `namespace Papers.arxiv_2312_04716` and are re-exported by `Papers/arxiv_2312_04716.lean`:

| Module | Sections | Main Contents |
| --- | --- | --- |
| `Papers/arxiv_2312_04716/YonedaBasics.lean` | Sections 2–4 | Strict and universal strict epimorphic families (`IsStrictEpiFamily`, `IsUniversalEffectiveEpiFamily`), Yoneda I (`yonedaI_equiv`, `yoneda_fullyFaithful`), Yoneda II (`yonedaII_natTransEquivCocone`, `yonedaII_isColimit`, `isColimitCoyonedaCocone`). |
| `Papers/arxiv_2312_04716/CocontinuousExtension.lean` | Section 5 | `Ensᵒᵖ` case (`pHatEns`, `ensOpCocontEquiv`), general cocontinuous extension (`pHat`, `cocontExt`, `cocontExtCompYonedaIso`), Yoneda III (`yonedaIII`), and colimit preservation (`preservesColimits_cocontExtToFunctor`). |
| `Papers/arxiv_2312_04716/ToposPrelims.lean` | Section 8 | Topological generators (`HasTopologicalGenerators`, `hasPretopologyTopologicalGenerators_canonicalPretopology_type`, `sheafEquivOfTopologicalGenerators`), sheaf condition (`isSheafFor_ofArrows_iff_yoneda_desc`), associated sheaf and canonical functors (`associatedSheafAdjunction`, `associatedSheafOfCoverDense`, `canonicalFunctor`), Grothendieck topoi (`IsGrothendieckTopos`, `toposSheafify`, `toposSheafifyAdj`), and morphisms of topoi (`ToposMorphism`). |
| `Papers/arxiv_2312_04716/CanonicalTopologyEquiv.lean` | Sections 8–9 | Dense-subsite property of the canonical functor (`canonicalFunctor_isDenseSubsite_canonicalTopology`) and canonical topology/pretopology self-sheaf equivalences (`canonicalTopologyEquiv`, `canonicalPretopologyEquiv`). |
| `Papers/arxiv_2312_04716/LeftAdjointExtension.lean` | Sections 6–8 | `LeftAdjointFunctor` (`LA[X, Y]`), `hp` and `cocontExtAdj`, Yoneda IV (`yonedaIV`), `IsFlatFunctor` and `ExactLeftAdjoint`, Yoneda V (`yonedaV`), `toposMorphismEquivELAOpp` (`TOP[X, Y] = ELA[Y, X]ᵒᵖ`), and `yonedaV_topos`. |
| `Papers/arxiv_2312_04716/SiteContinuity.lean` | Section 9 | Continuous flat functors (`IsContinuousToTopos`, `IsPretopologyContinuous`, `ContFlatFunctor`), Proposition 9.2 (`forall_isSheaf_hp_iff_isContinuous`, `forall_isSheaf_hp_iff_isPretopologyContinuous`). |
| `Papers/arxiv_2312_04716/Diaconescu.lean` | Section 9 | Corollary 9.3 (`ellSheaf`, `yonedaVI_preVI`), Lemma 9.4 / Yoneda VI (`yonedaVI`), and Proposition 9.5 (`toposSelfSheafEquiv`, `isEquivalence_canonicalYoneda_of_isGrothendieckTopos`). |
| `Papers/arxiv_2312_04716/FlatExactEquiv.lean` | Section 10 | Set-valued Yoneda VII (`isFlatFunctor_of_preservesFiniteLimits_type`), general Grothendieck topos Yoneda VII (`yonedaVII_of_equiv`, `yonedaVII`, `isFlatFunctor_iff_preservesFiniteLimits`), Step 3 counterexample and finite-limits repair (`not_hasFiniteColimits_elements_constPUnit_orderDualNat`, `hasFiniteLimits_elements`), and nontrivial witnesses. |

## Scope

- Every compiled definition, lemma, proposition, theorem, corollary, and proof in `main.tex` (up to `\end{document}`) is formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no additional axioms.
- For the smallness conventions of Section 2, presheaf and sheaf categories over a site `(C, J)` are formalized for small sites `[SmallCategory C]` in universe `u` (and large sites with `Type u`-small topological generators in Section 8), while target Grothendieck topoi `Z : Type u'` may be large locally `u`-small categories `[Category.{u} Z]` (matching `SGA4` and Section 8's discussion of topological generators).

## Formalization Notes

- **Proof of Lemma 10.1 (Yoneda VII), Step 3 (`main.tex:978-979`, `arXiv:2312.04716v1`)**: Step 3 states that if $\mathcal{C}$ has finite limits and $p$ is exact, then $\Gamma_p$ is cofiltered, adding parenthetically "(immediate, $\Gamma_p$ has finite colimits)". While the conclusion that $\Gamma_p$ is cofiltered (and Lemma 10.1 itself) holds as stated, the parenthetical justification that $\Gamma_p$ has finite colimits does not hold in general: for $\mathcal{C} = \mathbb{N}^{\mathrm{op}}$ (`OrderDual ℕ`) and $p = \mathrm{const}(\{\star\})$, `OrderDual ℕ` has finite limits (`hasFiniteLimits_orderDualNat`) and $p$ preserves finite limits (`preservesFiniteLimits_constPUnit_orderDualNat`), yet `p.Elements` has no initial object (`not_hasInitial_elements_constPUnit_orderDualNat`) and hence does not have finite colimits (`not_hasFiniteColimits_elements_constPUnit_orderDualNat`), while remaining cofiltered (`isCofiltered_elements_constPUnit_orderDualNat`). The valid deduction is that $\Gamma_p$ inherits finite *limits* (`hasFiniteLimits_elements`), and any category with finite limits is cofiltered (`isCofiltered_of_hasFiniteLimits`).
