# Constructing Nonstandard Hulls and Loeb Measures in Internal Set Theories

Lean 4 formalization of Karel Hrbacek and Mikhail G. Katz, *Constructing nonstandard hulls and Loeb measures in internal set theories* (`arXiv:2301.00367`, DOI [`10.1017/bsl.2022.43`](https://doi.org/10.1017/bsl.2022.43)).

## Formalization Notes

Formalization notes for Karel Hrbacek and Mikhail G. Katz, *Constructing nonstandard hulls and Loeb measures in internal set theories* (`arXiv:2301.00367`, DOI `10.1017/bsl.2022.43`). All counterexample and repaired declarations compile under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Proposition 4.12 (`embedding`, `main.tex:1080–1110`)

- **Compiled source statement**: Fix good $w \in I$ and $z \in J$ with $I, J$ standard and $\mathbb{S}_w \subseteq \mathbb{S}_z$, and an internal finitely-additive measure space $(\Omega, \mathcal{A}, \mu)$ in $\mathbb{S}_w$. Proposition 4.12 (`main.tex:1080–1083`) states:
  > *There is a standard embedding $\widehat{H} = \widehat{H}_{w,z}$ of $\widehat{\mathcal{B}}_w$ into $\widehat{\mathcal{B}}_z$ that preserves complements and countable unions and restricts to an isomorphism of $\mathcal{B}_w$ and $\mathcal{B}_z$. If $m_w$ is $\sigma$-finite, then also $\widehat{m}_w(B) = \widehat{m}_z(\widehat{H}(B))$ for all $B \in \widehat{\mathcal{B}}_w$.*

- **Note**:
  1. When the inclusion $\mathbb{S}_w \subsetneq \mathbb{S}_z$ is strict and the internal algebra $\mathcal{A}$ contains elements in $\mathbb{S}_z \setminus \mathbb{S}_w$ (for instance, $\mathcal{A} = \mathcal{P}(\Omega)$ for a standard infinite set $\Omega$), $\mathcal{B}_z$ can strictly exceed $\mathcal{B}_w$ in cardinality: for $A = [X]_z \in \mathcal{B}_z$ with $X \in (\mathcal{A} \cap \mathbb{S}_z) \setminus \mathbb{S}_w$, no corresponding $[X]_w$ lies in $\mathcal{B}_w$. Thus an embedding $\mathcal{B}_w \hookrightarrow \mathcal{B}_z$ cannot in general be surjective onto $\mathcal{B}_z$ (hence does not restrict to an isomorphism of $\mathcal{B}_w$ and $\mathcal{B}_z$).
  2. Furthermore, the explicit formula $\widehat{H}(B) = \widetilde{\Psi}_z(\widetilde{\boldsymbol{\Psi}}_w^{-1}(B))$ in the proof (`main.tex:1087`) maps the full space $[\Omega]_w$ to $\widetilde{\Psi}_z(\Omega \cap \mathbb{S}_w) \subsetneq [\Omega]_z$ whenever $\Omega \cap \mathbb{S}_w \subsetneq \Omega \cap \mathbb{S}_z$, so that formula does not preserve relative complements in $[\Omega]_z$. Moreover, a $\sigma$-algebra embedding extending `[X]_w ↦ [X ∘ h]_z` generally lives naturally on the Carathéodory $\sigma$-algebra $\overline{\mathcal{B}}_w \hookrightarrow \overline{\mathcal{B}}_z$ rather than the completed algebra $\widehat{\mathcal{B}}_w$ (where every subset of a null set in $\overline{\mathcal{B}}_w$ would have to be mapped compatibly under $\sigma$-unions).

- **Standard-Lean-axioms counterexamples**:
  - `Papers.arxiv_2301_00367.prop_embedding_literal_counterexample` (`Papers/arxiv_2301_00367/LoebMeasure.lean`) constructs a standard internal probability space `diracProbMeasureOnNat : InternalFinAddMeasure ℕ ℕ` ($\Omega = \mathbb{N}$, $\mathcal{A} = \mathcal{P}(\mathbb{N})$, $\mu(X) = \mathbf{1}_{0 \in X}$), countably incomplete ultrafilters $U_w$ on $\mathbb{N}$ and $U_z = U_w \otimes U_{\mathrm{big}}$ on $\mathbb{N} \times J_0$ satisfying `U_z.map Prod.fst = U_w` (corresponding to $\mathbb{S}_w \subseteq \mathbb{S}_z$), and `loebAddContent U_w M Set.univ = 1`, and proves that no surjection `loebAlgebra U_w M → loebAlgebra U_z (M.comap Prod.fst)` exists (via Cantor's theorem on $\lvert\mathcal{P}(\mathbb{N}^\mathbb{N})\rvert$ vs $\lvert\mathbb{N} \to \mathcal{P}(\mathbb{N})\rvert$).
  - `Papers.arxiv_2301_00367.prop_embedding_completed_counterexample` (`Papers/arxiv_2301_00367/LoebMeasure.lean`) further proves under the same standing hypotheses (`loebAddContent U_w M Set.univ = 1`) that no map on the completed Loeb $\sigma$-algebra `{ B // NullMeasurableSet B (loebPreMeasure U_w M hUw) } → { B // NullMeasurableSet B (loebPreMeasure U_z (M.comap h) hUz) }` preserving complements, countable unions, and `[X]_w ↦ [X ∘ h]_z` exists.

- **Formalization**:
  Formalized in `Papers/arxiv_2301_00367/LoebMeasure.lean`:
  - `Papers.arxiv_2301_00367.loebAlgebraEmbed` (with `loebAlgebraEmbed_injective`, `_empty`, `_univ`, `_compl`, `_inter`, `_union`, and `loebAddContent_loebAlgebraEmbed`): an injective Boolean-algebra homomorphism `loebAlgebra U_w M → loebAlgebra U_z (M.comap h)` sending `[X]_w ↦ [X ∘ h]_z` and preserving `loebAddContent`.
  - `Papers.arxiv_2301_00367.loebSigmaAlgebraEmbed` and `Papers.arxiv_2301_00367.loebSigmaAlgebraEmbedding` (constructed via truth-table representations `truthTable` and `range_truthTable_eq`, together with `loebPreMeasure_loebSigmaAlgebraEmbed_eq`): an injective $\sigma$-algebra homomorphism from `loebSigmaAlgebra U_w M` ($\overline{\mathcal{B}}_w$) into `loebSigmaAlgebra U_z (M.comap h)` ($\overline{\mathcal{B}}_z$) preserving $\emptyset$, `Set.univ`, complements, and countable unions, restricting on `loebAlgebra U_w M` to `[X]_w ↦ [X ∘ h]_z`, and preserving the Carathéodory measure $\overline{m}$ whenever `loebPreMeasure U_w M hUw` is $\sigma$-finite.
  - `Papers.arxiv_2301_00367.LoebMeasureAlgebra`, `Papers.arxiv_2301_00367.loebMeasureAlgebraEmbed`, and `Papers.arxiv_2301_00367.loebMeasureAlgebraEmbedding`: the completion-level measure-algebra embedding $\widehat{\mathcal{B}}_w / \mathcal{N}_w \hookrightarrow \widehat{\mathcal{B}}_z / \mathcal{N}_z$ (quotient of `NullMeasurableSet` modulo `loebPreMeasure`-null sets) preserving $\emptyset$, `Set.univ`, complements, countable unions, `[X]_w ↦ [X ∘ h]_z`, and the completed Loeb measure `loebMeasure` ($\widehat{m}$) when $\overline{m}_w$ is $\sigma$-finite.

## Source & Attribution

- **Title**: *Constructing nonstandard hulls and Loeb measures in internal set theories*
- **Author(s)**: Karel Hrbacek, Mikhail G. Katz
- **Copyright**: Copyright © 2023 Karel Hrbacek, Mikhail G. Katz (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2301.00367 (`arXiv:2301.00367`); DOI: https://doi.org/10.1017/bsl.2022.43
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All modules are formalized in `namespace Papers.arxiv_2301_00367` strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axioms:

- **Consistency of `BST`**: `Papers.arxiv_2301_00367.BoundedUltrapower` of `ZFSet.{u}` along a sequentially countably incomplete `(#ZFSet.{u})⁺`-good ultrafilter gives an explicit, non-vacuous standard-based model of `IsBSTExtension` (`exists_isBSTExtension`).
- **Subuniverses $\mathbb{S}_w$, ultrapowers, and coding**: Covers Sections 2, 3, and 5 (`IsWStandard`, `IsGoodW`, `IsKappaPlusGoodW`, `bstUltrafilter`, `phiEquiv`, Łoś's theorem `los_wStandard`, Transfer/Countable Idealization/Representability, $\kappa$-idealization and Keisler's Fubini product construction, $\Psi_{w,V}$, `CodesExternal`, $\widetilde{\Psi}_w$, and `quotientWEquivUltrapower`).
- **Nonstandard hulls**: Covers metric nonstandard hulls (Examples 4.1–4.3, Proposition 4.5, Remark 4.6, Theorem 4.7 completeness), uniform nonstandard hulls (Theorem 4.8 completeness, Hausdorffness, and uniform embedding—proved directly for Cauchy filters under the exact `Order.succ (max #ι ℵ₀)`-goodness hypothesis via actualization over `ι × ℕ`), internal normed vector space hulls (Section 4.4 Banach space structure), and neutrices and external numbers (Section 4.7 under Minkowski addition; Subsection 4.7 states no separate theorems on Minkowski multiplication).
- **Loeb measures and Lebesgue measure**: Covers the Loeb algebra $\mathcal{B}$, Carathéodory's condition (Lemma 4.9), $\overline{m}$ and $\widehat{m}$, and Theorem 4.13 + Albeverio et al. Proposition 3.2.5 identifying the pushforward Loeb space on the hyperfinite time line with Lebesgue measure on `[0, 1]`.
- **Statement discrepancy (Proposition 4.12, `embedding`)**: The literal claim in Proposition 4.12 (`main.tex:1080–1110`) that an embedding restricts to an isomorphism (surjection) onto $\mathcal{B}_z$ and embeds $\widehat{\mathcal{B}}_w \hookrightarrow \widehat{\mathcal{B}}_z$ fails when $\mathbb{S}_w \subsetneq \mathbb{S}_z$. Both standard-Lean-axioms counterexamples (`prop_embedding_literal_counterexample`, `prop_embedding_completed_counterexample`) and the sharp repaired embeddings on $\overline{\mathcal{B}}_w \hookrightarrow \overline{\mathcal{B}}_z$ (`loebSigmaAlgebraEmbedding`) and $\widehat{\mathcal{B}}_w / \mathcal{N}_w \hookrightarrow \widehat{\mathcal{B}}_z / \mathcal{N}_z$ (`loebMeasureAlgebraEmbedding`) are formalized and documented in [Formalization Notes](#formalization-notes). All downstream results (including Theorem 4.13) are unaffected and proved in full.

## Module Map

### Shared library extension

- [`PaperLib/Order/GoodUltrafilter/FubiniProd.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Order/Filter/GoodUltrafilter/FubiniProd.lean) (`PaperLib.Order.GoodUltrafilter.FubiniProd`): Keisler's 1965 product theorem showing that Fubini tensor products `U.fubiniProd V` preserve sequential countable incompleteness, cofinite semilattice goodness, and `κ`-goodness.

### Paper modules (`Papers/arxiv_2301_00367/`)

- [`Papers/arxiv_2301_00367.lean`](Papers/arxiv_2301_00367/): Umbrella module re-exporting all paper modules.
- [`BSTDefs.lean`](Papers/arxiv_2301_00367/BSTDefs.lean): Section 2 & Example 2.1 (`bstLanguage`, `IsBSTExtension`, `bst_transfer_{forall,exists}`, `stdSep`, `standardization`, `standardization_std`, `standardization_bstFormula`, `stdSep_unique`, `stdFun`, `pairM`, `IsFuncM`, `appM`, `zfFun`, `evalAt`, `monad_continuity_iff`).
- [`BSTModel.lean`](Papers/arxiv_2301_00367/BSTModel.lean): Non-vacuity consistency model (`BoundedUltrapower`, `boundedUltrapowerIncl`, `boundedUltrapowerEmb`, `isBSTExtension_boundedUltrapowerEmb`, `exists_isBSTExtension`, `exists_nonstandard_nat`).
- [`UltrapowerSubuniverse.lean`](Papers/arxiv_2301_00367/UltrapowerSubuniverse.lean): Sections 3.1, 5.1, and 5.2 (`IsWStandard`, Proposition 3.2, `IsGoodW`, `bstUltrafilter`, `exists_bstUltrafilter_eq`, Proposition 5.1, Corollaries 5.2–5.3 `phiEquiv`, Lemma 5.4 `los_wStandard`, Proposition 5.6 `isGoodW_iff_isCountablyIncomplete`, Proposition 3.4 `wStandardEmb`, `wStandard_countable_idealization`, `wStandard_representability`).
- [`Subuniverses.lean`](Papers/arxiv_2301_00367/Subuniverses.lean): Definition 5.7 (`IsKappaPlusGoodW`), Propositions 3.5 and 5.8 (`wStandard_kappa_idealization`, `exists_isKappaPlusGoodW_with_mem`), and Section 3.2 / Remark 5.5 coding (`psiCode`, `psiCodeZF`, Proposition 3.8, `CodesExternal`, `extSetOfCode`, `tildePsiCode`, `tildePsiInv`, `quotientW`, `quotientWEquivUltrapower`).
- [`MetricHulls.lean`](Papers/arxiv_2301_00367/MetricHulls.lean): Sections 4.1, 4.2, 4.4, and 4.7 (`MetricNonstandardHull`, `metricHullEmbed`, `ratNonstandardHullEquiv`, `discreteHullEquiv`, `natDiscreteHullEquiv`, `IsApproachable`, `tildeMetricHullEquiv`, `metricHullComap`, `metricHullFubini{Left,Right}`, Theorem 4.7 `completeSpace_metricNonstandardHull`, `InternalNormedHull`, `completeSpace_internalNormedHull`, `IsNeutrix`, `ExternalNumber`, `ofNeutrix_add`, `ofNeutrix_eq_iff`).
- [`UniformHulls.lean`](Papers/arxiv_2301_00367/UniformHulls.lean): Section 4.3 (`uniformSpaceOfFamily`, `t2Space_of_separating`, `UniformNonstandardHull`, `uniformHullEmbed`, Theorem 4.8 `t2Space_uniformNonstandardHull`, `isUniformEmbedding_uniformHullEmbed`, `completeSpace_uniformNonstandardHull`).
- [`LoebMeasure.lean`](Papers/arxiv_2301_00367/LoebMeasure.lean): Section 4.5 (`InternalFinAddMeasure`, `loebCarrier`, `loebCyl`, `loebAlgebra`, `loebAddContent`, Lemma 4.9 `loebAddContent_iUnion_eq_tsum`, `loebAddContent_isSigmaSubadditive`, `loebSigmaAlgebra`, `loebPreMeasure`, `loebMeasure`, `prop_embedding_literal_counterexample`, `prop_embedding_completed_counterexample`, `loebAlgebraEmbed`, `loebSigmaAlgebraEmbedding`, `LoebMeasureAlgebra`, `loebMeasureAlgebraEmbedding`).
- [`LebesgueFromLoeb.lean`](Papers/arxiv_2301_00367/LebesgueFromLoeb.lean): Section 4.6 (`hyperfiniteTimeLine`, `loebStMap`, `bulletSet`, `loebLebesgueSet`, `loebLebesgueMeasure`, `borel_mem_loebLebesgueSet`, `loebLebesgueMeasure_borel_eq_volume`, Theorem 4.13 + Albeverio et al. Proposition 3.2.5 `mem_loebLebesgueSet_iff_nullMeasurableSet`, `loebLebesgueMeasure_eq_volume`).
- [Formalization Notes](#formalization-notes): Formal record of the Proposition 4.12 statement discrepancy, counterexamples, and adjusted formulations.

## Source Correspondence

| Source item (`main.tex`) | Lean declaration(s) |
|:--- |:--- |
| Section 2 (`old`, lines 294–380): axioms B, T, S, BI | `IsBSTExtension`, `bst_transfer_forall`, `bst_transfer_exists`, `standardization`, `standardization_bstFormula`, `stdSep_unique`, `exists_isBSTExtension` |
| Example 2.1 (`classuse`, lines 370–376) | `monad_continuity_iff` |
| Definition 3.1 (`def1`, lines 397–403) | `IsWStandard`, `isWStandard_iff_of_mem` |
| Proposition 3.2 (`propos`, lines 406–413) | `isWStandard_of_isStandard`, `forall_isWStandard_imp_isStandard_iff`, `isWStandard_appM` |
| Definition 3.3 (`good`, lines 428–434) | `IsGoodW`, `isGoodW_of_nonstandard_nat`, `isGoodW_pairM`, `exists_nonstandard_nat` |
| Proposition 3.4 (`univ`, lines 438–462) | `wStandardEmb`, `wStandard_transfer_{forall,exists}`, `wStandard_countable_idealization`, `wStandard_representability` |
| Proposition 3.5 (`satuniv`, lines 481–488) | `wStandard_kappa_idealization` |
| Subsection 3.2 (lines 508–524, Prop. 3.8 `rulesforpsi`, Def. 3.9, Def. 3.10 `coding2`) | `stdSep`, `standardization_std`, `stdFun`, `psiCode`, `psiCodeZF`, `psiCode_*`, `CodesExternal`, `extSetOfCode`, `quotientW`, `tildePsiCode`, `tildePsiInv`, `tildePsiCode_*` |
| Subsection 4.1 (`nshulls`, lines 649–719) | `IsFinitePoint`, `FiniteSeq`, `metricHullPreDist`, `metricHullRel`, `MetricNonstandardHull`, `metricHullEmbed`, `isometry_metricHullEmbed` |
| Example 4.1 (`exx1`, lines 722–746) | `ratNonstandardHullEquiv`, `ratNonstandardHullEquiv_embed` |
| Example 4.2 (`exx2`, lines 749–759) | `discreteHullEquiv`, `natDiscreteHullEquiv`, `discreteHullEquiv_embed` |
| Example 4.3 (`exx3`, lines 761–775) | `IsApproachable`, `isApproachable_iff_mem_closure_range`, `isApproachable_rat`, `exists_not_isApproachable_nat_discrete` |
| Proposition 4.5 (Remark 4.4, lines 780–802) | `TildeMetricNonstandardHull`, `tildeMetricHullEquiv` |
| Remark 4.6 (`remark6`, lines 804–814) | `metricHullComap`, `isometry_metricHullComap`, `metricHullFubini{Left,Right}` |
| Theorem 4.7 (`nshull`, lines 824–863) | `completeSpace_metricNonstandardHull` |
| Theorem 4.8 (`nshulls2`, lines 869–935) | `UniformNonstandardHull`, `t2Space_uniformNonstandardHull`, `isUniformEmbedding_uniformHullEmbed`, `completeSpace_uniformNonstandardHull` |
| Subsection 4.4 (`inthulls`, lines 950–989) | `limitedSubmodule`, `infinitesimalSubmodule`, `InternalNormedHull`, `completeSpace_internalNormedHull` |
| Subsection 4.5 (`loeb`, lines 995–1057; Lemma 4.9) | `InternalFinAddMeasure`, `loebCarrier`, `loebCyl`, `loebAlgebra`, `loebAddContent`, `loebAddContent_iUnion_eq_tsum`, `loebAddContent_isSigmaSubadditive`, `loebSigmaAlgebra`, `loebPreMeasure`, `loebMeasure` |
| Proposition 4.12 (`embedding`, lines 1080–1110) | `prop_embedding_literal_counterexample`, `prop_embedding_completed_counterexample` (refutations on $\mathcal{B}_z$ and $\widehat{\mathcal{B}}_z$); `loebAlgebraEmbed`, `loebSigmaAlgebraEmbedding`, `loebMeasureAlgebraEmbedding` (repaired embeddings; see `## Formalization Notes`) |
| Theorem 4.13 (`lebesgue`, lines 1116–1182) | `hyperfiniteTimeLine`, `loebStMap`, `bulletSet`, `loebLebesgueSet`, `loebLebesgueMeasure`, `mem_loebLebesgueSet_iff_nullMeasurableSet`, `loebLebesgueMeasure_eq_volume` |
| Subsection 4.7 (lines 1186–1225) | `IsNeutrix`, `isNeutrix_{bot,top,monad_zero,galaxy_zero}`, `IsNeutrix.subset_or_subset`, `ExternalNumber`, `ofNeutrix_add`, `ofNeutrix_eq_iff` |
| Proposition 5.1 & Corollaries 5.2–5.3 (`isomorphism`, `isom1`, `isom2`) | `bstUltrafilter`, `exists_bstUltrafilter_eq`, `evalAt_{eq,mem}_iff_ultrapower`, `phiEquiv`, `phiEquiv_standard` |
| Lemma 5.4 (`los`) & Remark 5.5 (`ultrapower`) | `los_wStandard`, `quotientWEquivUltrapower` |
| Proposition 5.6 (`cinc`), Definition 5.7 (`kappasat`), Proposition 5.8 (`satunivcopy`) | `isGoodW_iff_isCountablyIncomplete`, `IsKappaPlusGoodW`, `wStandard_kappa_idealization`, `exists_isKappaPlusGoodW_with_mem`, `Ultrafilter.isKappaGood_fubiniProd_of_isSeqCountablyIncomplete` |
