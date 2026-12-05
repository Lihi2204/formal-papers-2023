# Formalising Yoneda Ext in Univalent Foundations (`arXiv:2302.12678v1`)

Lean 4 formalization of Jarl G. Taxerås Flaten, *"Formalising Yoneda Ext in Univalent Foundations"*
(`arXiv:2302.12678v1`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Mathematical Scope

This formalization covers all definitions, lemmas, propositions, theorems, and corollaries of
`arXiv:2302.12678v1` (with the typographical fibre-target correction in Lemma XII.5.5 at
`yext.tex:975` documented under `## Formalization Notes` below) across nine paper modules and
one reusable `PaperLib` module:

1. **Pointed Groupoids & Homotopy Fibres** (`PaperLib.CategoryTheory.Groupoid.HomotopyFiber`
   and `Papers.arxiv_2302_12678.FibreSequence`): pointed groupoids `PointedGroupoid`, pointed
   functors `PointedFunctor`, homotopy fibres `HomotopyFiber`, fibre sequences `IsFibreSequence`,
   and the six-term exact sequence `1 → π₁(F) → π₁(E) → π₁(B) → π₀(F) → π₀(E) → π₀(B)` of a
   fibre sequence of pointed groupoids (ported from `Coq-HoTT` / `hottbook` Theorem 8.4.6).
2. **Abelian Short Exact Sequences & Group-Extension Bridge** (`Papers.arxiv_2302_12678.AbSES`):
   short exact sequences `AbSES B A` (`0 → A → E → B → 0`) in `AddCommGrpCat.{u}`, canonical bridges
   (`equivExactExtension` and `equivShortExact`) to `TauCeti.ExactStructure.Extension` and
   `Mathlib.Algebra.Homology.ShortComplex.ShortExact`, the trivial extension `AbSES.trivial`,
   splittings `AbSES.Splits`, and concrete extensions `intTwoSES`, `zmodFourSES`, and
   `zmodFourSESULift`.
3. **Path Data, Groupoid Structure, Retakh's Isomorphism & Projectives**
   (`Papers.arxiv_2302_12678.PathData`): path data `PathData` and `PathDataIso`, the short five
   lemma (`PathData.bijective`, `pathDataIsoEquivPathData`), the groupoid structure on `AbSES B A`
   (`instGroupoidAbSES`), `Ext1 B A` as connected components, Retakh's loop-space isomorphism
   `retakhMulEquiv : Aut(AbSES.trivial B A) ≃* Multiplicative (B ⟶ A)` and `retakhAddEquiv`,
   and canonical `CategoryTheory.Projective` characterizations (`projective_iff_forall_ext1_eq_pt`).
4. **Pullbacks, Pushouts & Bifunctoriality** (`Papers.arxiv_2302_12678.PullbackPushout`):
   pullbacks `pullback g E` and pushouts `pushout f E`, $1$-functoriality of `AbSES`, pullback and
   pushout recognition criteria (`pullbackCharacterisationIso`, `pushoutCharacterisationIso`,
   `pushoutPullbackIsoOfSquare`), bifunctoriality of `Ext1`, and naturality of Retakh's
   isomorphism (`pi1Map_pullback_retakhForward`, `pi1Map_pushout_retakhForward`, `retakhNatIso`).
5. **Baer Sum & Abelian Group Structure on `Ext¹`** (`Papers.arxiv_2302_12678.BaerSum`):
   direct sums `directSum`, the Baer sum `absesBaerSum` and `baerSum`, Mac Lane's second proof
   that `Ext1 B A` is an abelian group (`instAddCommGroupExt1`), additivity of `pullbackExt1` and
   `pushoutExt1`, the bifunctor `Ext1Functor`, and the additive group equivalence
   `ext1AddEquivTauCetiExt1` with `TauCeti.ExactStructure.Ext1`.
6. **Pullback Fibre Sequence & Six-Term Exact Sequence**
   (`Papers.arxiv_2302_12678.PullbackFibreSeq`): the quotient extension `quotientSES` for a
   trivialization of `i^*(F)`, contraction of the comparison fibres (`cxfibPullback_fiber_iso`,
   `pullback_isFibreSequence`), identification of the homotopy connecting map with pushout
   (`connectingPi1Pi0_pullback_retakhForward`), exactness of the six-term sequence
   `sixTermSequence_exact`, and `Ext¹(ℤ/n, A) ≃+ A / nA` (`ext1ZModAddEquiv`,
   `ext1ZModULiftAddEquiv`).
7. **Higher Yoneda `Extⁿ` & Splicing** (`Papers.arxiv_2302_12678.HigherES`):
   length-`n` exact sequences `ES n B A`, pullbacks `esPullback`, pushouts `esPushout`, splicing
   `splice` and `generalSplice`, zig-zag equivalence `ESZig` and `ESEqrel`, `ExtN n B A`, degree-$0$
   and degree-$1$ identifications (`ExtN.ext0Equiv`, `ExtN.ext1Equiv`), and splice balance
   (`generalSpliceExtN_pullback_eq_generalSpliceExtN_pushout`).
8. **Mac Lane's Lemmas XII.5.3–XII.5.5 & Contravariant Long Exact Sequence**
   (`Papers.arxiv_2302_12678.LongExactSequence`): two-step splice equivalence `lem53_tfae`,
   type-II family characterization `lem54_pushoutFiber_iff_esIIFamily`, general inductive step
   `lem55_tfae`, exactness of the contravariant long exact sequence of pointed sets
   `thm_les_exact`, and the concrete degree-`1` and degree-`2` witness `lem55_rfiber_witness` for
   the `\fib{i^*}(E)` target in Lemma XII.5.5 item (1) (`yext.tex:975`).
9. **Additive Cyclic Computation & Concrete Non-Vacuity Benchmarks**
   (`Papers.arxiv_2302_12678.Examples`): `ext1ZModIntAddEquiv : Ext1 (ZMod n) ℤ ≃+ ZMod n`,
   non-triviality of `Ext1 (ZMod 2) (ZMod 2)` (`ext1_zmodTwo_nontrivial`), and concrete
   instantiations of `pullback_isFibreSequence` and `thm_les_exact`.

In the source paper's Homotopy Type Theory setting (`yext.tex:405-416`, `lem:abses-path-data`),
univalence identifies the path type `E = F` in `AbSES B A` with `PathDataIso E F` and
`PathData E F`, and `Ext¹(B, A)` is the set truncation `Tr 0 (AbSES B A)`. In Lean 4's
intensional type theory with `propext`, `Classical.choice`, and `Quot.sound` (where propositional
equality `E = F` is a `Prop`), `AbSES B A` is formalized as a `CategoryTheory.Groupoid` with
morphisms `PathDataIso E F` and connected components `Ext1 B A = pi0 (abSESPointedGroupoid B A)`,
together with the Short Five Lemma equivalences `pathDataIsoEquivPathData : PathDataIso E F ≃
PathData E F` and `abSESIsoEquivPathData : (E ≅ F) ≃ PathData E F` (as well as `abSESEqEquiv` and
`not_nonempty_eq_equiv_pathDataIso` recording the distinction from propositional equality).

## Section-to-Module Mapping

| Paper Section / Result (`yext.tex`) | Lean Module | Key Declarations |
| --- | --- | --- |
| `§4` Pointed groupoids, homotopy fibres & fibre sequences (`sec:fibre-sequence`, lines 626–630) | `PaperLib.CategoryTheory.Groupoid.HomotopyFiber`, `Papers.arxiv_2302_12678.FibreSequence` | `CategoryTheory.HomotopyFiber`, `CategoryTheory.cxfib`, `CategoryTheory.IsFibreSequence`, `CategoryTheory.connectingPi1Pi0`, `CategoryTheory.IsFibreSequence.pi1Map_injective`, `CategoryTheory.IsFibreSequence.range_pi1Map_eq_ker_pi1Map`, `CategoryTheory.IsFibreSequence.connectingPi1Pi0_eq_pt_iff`, `CategoryTheory.IsFibreSequence.pi0Map_eq_pt_iff_mem_range_connecting`, `CategoryTheory.IsFibreSequence.pi0Map_eq_pt_iff_mem_range_pi0Map` |
| `§3.1` Abelian short exact sequences (`ssec:ses`, `list:abses`, lines 336–378) | `Papers.arxiv_2302_12678.AbSES` | `AbSES`, `AbSES.equivExactExtension`, `AbSES.equivShortExact`, `AbSES.trivial`, `AbSES.Splits`, `AbSES.splits_iff_exists_section`, `AbSES.splits_iff_exists_retraction`, `intTwoSES`, `zmodFourSES`, `zmodFourSESULift`, `not_splits_zmodFourSES` |
| `§3.1` Path data, Short Five Lemma, groupoid (`ssec:ses`, `list:abses-path-data-iso`, `lem:abses-path-data`, lines 380–416) | `Papers.arxiv_2302_12678.PathData` | `PathData`, `PathDataIso`, `PathData.bijective`, `pathDataIsoEquivPathData`, `abSESIsoEquivPathDataIso`, `abSESIsoEquivPathData`, `abSESEqEquiv`, `not_nonempty_eq_equiv_pathDataIso`, `instGroupoidAbSES` |
| `§3.1` `Ext¹`, Retakh's isomorphism, projectives (`ssec:ses`, `list:ext`, `prop:retakh`, `list:abprojective`, `prop:projective-iff-ext-vanishes`, lines 370–464) | `Papers.arxiv_2302_12678.PathData` | `Ext1`, `Ext1.mk`, `Ext1.pt`, `retakhForward`, `retakhBackward`, `retakhMulEquiv`, `retakhAddEquiv`, `projective_iff_forall_ext1_subsingleton`, `projective_iff_forall_ext1_eq_pt`, `subsingleton_ext1_int`, `subsingleton_ext1_ulift_int`, `subsingleton_ext1_free` |
| `§3.2` Pullbacks, pushouts, functoriality (`eqn:bifunctor-law`, `prop:pullback-characterisation`, lines 466–552) | `Papers.arxiv_2302_12678.PullbackPushout` | `pullback`, `pushout`, `pullbackFunctor`, `pushoutFunctor`, `pullbackCompNatIso`, `pushoutCompNatIso`, `pushoutPullbackNatIso`, `pullbackCharacterisationIso`, `pushoutCharacterisationIso`, `pushoutPullbackIsoOfSquare`, `pullbackExt1`, `pushoutExt1`, `pushoutExt1_pullbackExt1` |
| `§3.3` Baer sum & `Ext1Functor` (`ssec:baer-sum`, lines 554–607) | `Papers.arxiv_2302_12678.BaerSum` | `directSum`, `absesBaerSum`, `absesBaerSumZeroLeftIso`, `absesBaerSumCommIso`, `absesBaerSumZeroRightIso`, `absesBaerSumAssocIso`, `absesBaerSumNegLeftIso`, `baerSum`, `instAddCommGroupExt1`, `pushoutExt1_add`, `pullbackExt1_add`, `Ext1Functor`, `ext1AddEquivTauCetiExt1` |
| `§4` Pullback fibre sequence (`sec:fibre-sequence`, `thm:pullback-fibre-sequence`, `eq:cxfib-hfiber-path-data`, lines 609–713) | `Papers.arxiv_2302_12678.PullbackFibreSeq` | `quotientSection`, `quotientSES`, `pullbackQuotientSESIso`, `pullbackCompTrivialIso`, `pullbackCompTrivialIso_pt`, `cxfibPullback`, `cxfibPullbackObjQuotientIso`, `cxfibPullback_isEquivalence`, `cxfibPullback_fiber_iso`, `pullback_isFibreSequence` |
| `§4` Loops isomorphism naturality (`eq:loops-hom`, lines 717–741) | `Papers.arxiv_2302_12678.PullbackPushout`, `Papers.arxiv_2302_12678.PullbackFibreSeq` | `pi1Map_pullback_retakhForward`, `retakhBackward_pi1Map_pullback`, `pi1Map_pushout_retakhForward`, `retakhBackward_pi1Map_pushout`, `retakhMulEquiv_naturality_left`, `retakhMulEquiv_naturality_right`, `retakhNatIso` |
| `§4` Six-term exact sequence & cyclic `Ext¹` (`prop:six-term`, `cor:ext-cyclic`, lines 743–782) | `Papers.arxiv_2302_12678.PullbackFibreSeq`, `Papers.arxiv_2302_12678.Examples` | `connectingHom`, `connectingPi1Pi0_pullback_retakhForward`, `connectingAddMonoidHom`, `sixTermSequence`, `sixTermSequence_mono_zero`, `sixTermSequence_exact`, `cyclicSES`, `cyclicSESULift`, `ext1ZModEquiv`, `ext1ZModAddEquiv`, `ext1ZModULiftAddEquiv`, `ext1ZModIntAddEquiv` |
| `§5.1` Higher exact sequences `ES n`, `Extⁿ`, splicing (`sec:les`, lines 794–874) | `Papers.arxiv_2302_12678.HigherES` | `ES`, `ES.trivial`, `esPullback`, `esPushout`, `splice`, `generalSplice`, `ESZig`, `ESEqrel`, `ExtN`, `ExtN.pt`, `pullbackExtN`, `pushoutExtN`, `spliceExtN`, `generalSpliceExtN`, `ExtN.ext0Equiv`, `ExtN.ext1Equiv`, `spliceExtN_pullback_eq_spliceExtN_pushout`, `generalSpliceExtN_pullback_eq_generalSpliceExtN_pushout` |
| `§5.2` Mac Lane's Lemmas XII.5.3–XII.5.5 & LES (`thm:les`, `lem:5-3-prelim`, `lem:5-3`, lines 875–992) | `Papers.arxiv_2302_12678.LongExactSequence` | `lem53Prelim`, `lem53_pullbackFiber_iff_pushoutFiber`, `lem53_tfae`, `ESIIFamily`, `lem54_pushoutFiber_iff_esIIFamily`, `RFiber`, `lem55Prelim`, `lem55_step`, `lem55_tfae`, `les_exact_deg0_proj_injective`, `les_exact_deg0_incl`, `les_exact_at_connecting`, `les_exact_at_pullback_proj`, `les_exact_at_pullback_incl`, `thm_les_exact`, `lem55_rfiber_witness` |
| Intended-domain benchmarks | `Papers.arxiv_2302_12678.Examples` | `ext1_mk_zmodFourSES_ne_zero`, `ext1_zmodTwo_nontrivial`, `zmodFourSES_isFibreSequence`, `zmodFourSESULift_isFibreSequence`, `intTwoSES_les_exact`, `intTwoSES_ulift_les_exact` |

## Formalization Notes

1. **Fibre target in Mac Lane's Lemma XII.5.5 (`yext.tex`, Section 5.2, line 975 in `arXiv:2302.12678v1`)**:
   - **Compiled source statement**: For $n > 0$, $F : \mathrm{ES}^n(B, A)$, and $E : \mathrm{ES}^1(C, B)$ ($B \xrightarrow{i} E.\mathrm{middle} \to C$), item~(1) of Lemma~XII.5.5 prints $\mathrm{fib}_{i^*}(E)$ rather than $\mathrm{rfiber}_{i^*}(F)$.
   - **Mathematical discrepancy**: Because $i \colon B \to E.\mathrm{middle}$ has codomain $E.\mathrm{middle}$ (the middle term of $E : \mathrm{ES}^1(C, B)$), pullback $i^* \colon \mathrm{ES}^n(E.\mathrm{middle}, A) \to \mathrm{ES}^n(B, A)$ acts contravariantly into $\mathrm{ES}^n(B, A)$, so its fibre is taken over $F : \mathrm{ES}^n(B, A)$ via the relation fibre $\mathrm{rfiber}_{i^*}(F)$ defined in the preceding paragraph (`yext.tex:962`) and used in the proof (`yext.tex:982-986`).
   - **Formalization & witness**: Using `RFiber E.inclusion F`, `Papers.arxiv_2302_12678.lem55_tfae` (`Papers/arxiv_2302_12678/LongExactSequence.lean`) proves the full three-way equivalence between `Nonempty (RFiber E.inclusion F)`, `ESIIFamily (n := m) F E`, and `ESEqrel (m + 2) C A (ES.trivial (m + 2) C A) (splice F E)` for all degrees $n = m + 1 \ge 1$ (specializing to `lem53_tfae` at $m = 0$ via `nonempty_rfiber_one_iff_homotopyFiber`), supporting the full long exact sequence `Papers.arxiv_2302_12678.thm_les_exact`. Moreover, `Papers.arxiv_2302_12678.lem55_rfiber_witness` instantiates `lem55_tfae` on `E₀ = intTwoSES` ($0 \to \mathbb{Z} \xrightarrow{2} \mathbb{Z} \to \mathbb{Z}/2 \to 0$) with `F₀ = AbSES.trivial (AddCommGrpCat.of ℤ) (AddCommGrpCat.of (ZMod 2))` (where `AddCommGrpCat.of ℤ ≠ AddCommGrpCat.of (ZMod 2)` prevents `E₀` from lying in the codomain of $i^*$) and on `E₁ = zmodFourSES` ($0 \to \mathbb{Z}/2 \xrightarrow{2} \mathbb{Z}/4 \to \mathbb{Z}/2 \to 0$) with `F₁ = ES.trivial 2 (AddCommGrpCat.of (ZMod 2)) (AddCommGrpCat.of (ZMod 2))` in degree $n = 2$.

## Source & Attribution

* **Title**: *Formalising Yoneda Ext in Univalent Foundations*
* **Author(s)**: Jarl G. Taxerås Flaten
* **Copyright**: Copyright (c) 2023 Jarl G. Taxerås Flaten (`\Copyright{Jarl G. Taxerås Flaten}`)
* **Source**: https://arxiv.org/abs/2302.12678 (`arXiv:2302.12678v1`); arXiv cs.LO (2023)
* **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
* **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
* **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
