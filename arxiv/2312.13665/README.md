# Coherency Properties for Monoids of Transformations and Partitions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Authors**: Matthew Brookes, Victoria Gould, Nik Ruškuc
- **Title**: Coherency properties for monoids of transformations and partitions
- **arXiv**: `arXiv:2312.13665v1` (https://arxiv.org/abs/2312.13665)
- **Journal**: *Mathematika*, 2025, DOI `10.1112/mtk.70005`
- **Lean Namespace**: `Papers.arxiv_2312_13665`
- **Axioms**: Complete formalization of Sections 1–5 proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Mathematical Overview

A monoid $S$ is *right coherent* if every finitely generated subact of every finitely presented right $S$-act is finitely presented, and *weakly right coherent* if every finitely generated right ideal of $S$ is finitely presented; left coherency and weak left coherency are defined dually.

This formalization establishes the main theorem of Brookes, Gould, and Ruškuc (`arXiv:2312.13665`): for every infinite set $X$, the symmetric inverse monoid $\mathcal{I}_X$ (`InverseSemigroup.PartialPerm X`), the full transformation monoid $\mathcal{T}_X$ (`(Function.End X)ᵐᵒᵖ`), the partial transformation monoid $\mathcal{PT}_X$ (`PartialTransformation X`), and the partition monoid $\mathcal{P}_X$ (`Semigroup.PartitionDiagram X`) are all weakly left and weakly right coherent, yet neither left nor right coherent.

## Section-to-Module Mapping

| Paper Section & Results | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2: Right congruences, finitely generated right congruences and subacts, right ideals, right annihilator congruences, (weak) right/left coherency, idempotent order | `Papers.arxiv_2312_13665.Preliminaries` | `RightCon`, `rightConGen`, `YSeq`, `mem_rightConGen_iff_ySeq`, `RightCon.IsFG`, `not_isFG_iSup_of_strictMono`, `rightAnnCong`, `IsRightCoherent`, `IsWeaklyRightCoherent`, `IsLeftCoherent`, `IsWeaklyLeftCoherent`, `IdemLE`, `inverseSemigroup_greenRLE_iff_idemLE` |
| Section 2: Partial transformation monoid $\mathcal{PT}_X$, Green's preorders on $\mathcal{I}_X$, $\mathcal{T}_X$, and $\mathcal{PT}_X$, and canonical embeddings | `Papers.arxiv_2312_13665.TransformationCarrier` | `PartialTransformation`, `partialPerm_greenRLE_iff`, `partialPerm_greenLLE_iff`, `partialPermToPartialTransformationHom`, `endOpToPartialTransformationHom`, `partialTransformationToEndOpHom` |
| Section 3: Lemma `\label{lem:r cong gen by (1,g)}`, Corollary `\label{cor:idem}`, Corollary `\label{pro:regwc}`, and weak coherency Theorems `\label{thm:Ix Tx PTx WRC}`, `\label{thm: Px WRC}` | `Papers.arxiv_2312_13665.WeakCoherency` | `rightConGen_singleton_one_eq`, `rightAnnCong_bot_idem_eq`, `isWeaklyRightCoherent_iff_principalRightIdeal_inf_isFG`, `isWeaklyLeftCoherent_iff_principalLeftIdeal_inter_isFG`, `partialPerm_isWeaklyRightCoherent`, `endOp_isWeaklyRightCoherent`, `partialTransformation_isWeaklyRightCoherent`, `partialPerm_isWeaklyLeftCoherent`, `endOp_isWeaklyLeftCoherent`, `partialTransformation_isWeaklyLeftCoherent`, `partitionDiagram_isWeaklyRightCoherent`, `partitionDiagram_isWeaklyLeftCoherent` |
| Section 4 (`\label{sec:annihilators}`, part 1): Finitely presented monoid $P(g,h,e)$, faithful representation in $\mathcal{I}_{\mathbb{Z}}$, and barrier conditions `(NC1)`–`(NC4)` | `Papers.arxiv_2312_13665.PresentedMonoidP` | `PGen`, `pRelations`, `PresentedP`, `exists_normal_form`, `pPrimeSubmonoid`, `presentedPMulEquiv`, `SatisfiesNCConditions`, `presentedP_satisfiesNCConditions` |
| Section 4 (`\label{sec:annihilators}`, part 2): Generating set of $r(e \langle (1, g) \rangle)$, strict ascending chain $\langle Y_n \rangle \neq \langle Y_{n+1} \rangle$, and non-coherency barriers | `Papers.arxiv_2312_13665.Annihilators` | `annGenSet`, `rightAnnCong_rightConGen_one_g`, `ySet`, `ySet_rightConGen_ne_succ`, `not_isRightCoherent_and_not_isLeftCoherent_of_nc`, `not_isRightCoherent_and_not_isLeftCoherent_of_emb_presentedP` |
| Section 5 & Section 1 (`theorem*`): Non-coherency of $\mathcal{I}_X$, $\mathcal{T}_X$, $\mathcal{PT}_X$, and $\mathcal{P}_X$ and combined main theorem | `Papers.arxiv_2312_13665.NonCoherency` | `partialPermEmbOfEmbedding`, `presentedPToPartialPermMulHom`, `partialPermToPartitionDiagramHom`, `partialPerm_not_isRightCoherent_and_not_isLeftCoherent`, `partialTransformation_not_isRightCoherent_and_not_isLeftCoherent`, `endOp_not_isRightCoherent_and_not_isLeftCoherent`, `partitionDiagram_not_isRightCoherent_and_not_isLeftCoherent`, `transformation_and_partition_not_coherent`, `main_theorem` |
| Entrypoint re-exporting all modules | `Papers.arxiv_2312_13665` | Re-exports all modules above |

## Source & Attribution

- **Source paper**: Matthew Brookes, Victoria Gould, Nik Ruškuc, *Coherency properties for monoids of transformations and partitions*, `arXiv:2312.13665` (https://arxiv.org/abs/2312.13665), *Mathematika* (2025), DOI https://doi.org/10.1112/mtk.70005.
- **Copyright & license**: Original paper copyright (c) 2025 the author(s), distributed under the Creative Commons Attribution 4.0 International License (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/; full legal code at https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties.
- **Modifications**: Mathematical definitions, theorem statements, and proofs were translated and formalized in Lean 4. No endorsement by the original authors is implied.
