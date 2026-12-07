# $\gamma$-Chiral is same as Chiral (`arXiv:2311.12899v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Shrinit Singh, *"$\gamma$-Chiral is same as Chiral"* (`arXiv:2311.12899v1`,
2023-11-21).

## Source & Attribution

- **Title**: *$\gamma$-Chiral is same as Chiral*
- **Author(s)**: Shrinit Singh (Department of Mathematics, Shiv Nadar Institution of Eminence, India)
- **Copyright**: Copyright © 2023 Shrinit Singh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2311.12899 (`arXiv:2311.12899v1`, `arXiv:2311.12899v1`); arXiv math.GR (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, lemma, theorem, and remark in the compiled preprint `SS_Zerowork.tex` is
formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no
imported megatheorems and no unformalized sections. All paper-specific declarations reside in
`namespace Papers.arxiv_2311_12899`, reusing Mathlib's `FreeGroup` and `MulAut` together with word
evaluation `FreeGroup.evalWord` and verbal image sets `Group.wordValues`.

## Mathematical Summary & Module Map

Let $F_d = \mathrm{FreeGroup}(\mathrm{Fin}\; d)$ be the free group of rank $d$, and for a group $G$
and word $w \in F_d$ let $G_w = w(G^d)$ denote the image of the word evaluation map
$G^d \to G$. An anti-automorphism of a group $H$ is a bijection $\gamma : H \to H$ satisfying
$\gamma(ab) = \gamma(b)\gamma(a)$ for all $a, b \in H$. Gordeev, Kunyavskiĭ, and Plotkin (2018)
introduced $\gamma$-chirality of words ($\exists G,\; G_w \ne G_{\gamma(w)}$ for $\gamma \in AA(F_d)$)
and $\gamma$-chirality of groups ($\exists d, w \in F_d,\; G_w \ne \gamma(G_w)$ for
$\gamma \in AA(G)$), specializing at $\gamma(x) = x^{-1}$ to ordinary chirality (non-closure of
$G_w$ under inversion). Singh proves that both notions — as well as weak $\gamma$-chirality of
finite groups — are independent of the chosen anti-automorphism $\gamma$.

| Source location (`SS_Zerowork.tex`) | Module | Principal Lean declarations |
|:--- |:--- |:--- |
| Introduction (lines 79–83): word maps, $AA(G)$, bijection $A(G) \leftrightarrow AA(G)$ | `Papers/arxiv_2311_12899/Defs.lean` | `exampleWord`, `evalWord_exampleWord`, `IsMulAntiAut`, `MulAntiAut`, `MulAntiAut.inv`, `mulAutEquivMulAntiAut`, `mulAntiAutEquivMulEquivOp`, `isMulAntiAut_comp_inv_iff` |
| Abstract (line 73) & Definition 1 (lines 87–92): chiral and $\gamma$-chiral words and groups | `Papers/arxiv_2311_12899/Defs.lean` | `IsGammaChiralWord`, `IsChiralWord`, `isChiralWord_iff_isGammaChiralWord_inv`, `exists_group_wordValues_ne_iff_univ`, `twistedEvalWord`, `IsGammaChiralGroup`, `IsChiralGroup`, `isChiralGroup_iff_isGammaChiralGroup_inv` |
| Lemma `\label{lem}` (lines 100–112): $G_w = G_{\theta(w)} = \zeta(G_w)$ | `Papers/arxiv_2311_12899/MainResults.lean` | `wordValues_mulAut_freeGroup`, `image_mulAut_wordValues`, `wordValues_eq_of_mulAut` |
| Goal (line 94) & Theorem `\label{thm: thm1}` (lines 113–125): word chirality $\iff$ $\gamma$-chirality | `Papers/arxiv_2311_12899/MainResults.lean` | `wordValues_mulAntiAut_eq_wordValues_inv`, `isChiralWord_iff_isGammaChiralWord_of_freeGroup`, `isChiralWord_iff_isGammaChiralWord`, `isChiralWord_tfae` |
| Goal (line 94) & Group chirality theorem (lines 127–132): group chirality $\iff$ $\gamma$-chirality | `Papers/arxiv_2311_12899/MainResults.lean` | `image_mulAntiAut_wordValues_eq_wordValues_inv`, `range_twistedEvalWord_eq_wordValues_inv`, `isChiralGroup_iff_isGammaChiralGroup`, `isChiralGroup_tfae` |
| Weak $\gamma$-chirality definition, remark, and invariance (lines 134–143) | `Papers/arxiv_2311_12899/Defs.lean`, `Papers/arxiv_2311_12899/MainResults.lean` | `wordFiber`, `twistedWordFiber`, `IsWeaklyGammaChiralPair`, `IsWeaklyChiralPair`, `IsWeaklyGammaChiralGroup`, `IsWeaklyChiralGroup`, `twistedWordFiberEquiv`, `isWeaklyGammaChiralPair_iff_isWeaklyChiralPair`, `isWeaklyGammaChiralGroup_iff_isWeaklyChiralGroup`, `isWeaklyChiralGroup_tfae`, `IsGammaChiralGroup.isWeaklyGammaChiralGroup`, `not_isGammaChiralGroup_and_isWeaklyGammaChiralGroup_iff` |
| Concrete achiral benchmarks & 63-element chiral witness ($\mathbb{Z}_7 \rtimes \mathbb{Z}_9$) | `Papers/arxiv_2311_12899/Witnesses.lean` | `not_isChiralGroup_of_commGroup`, `not_isWeaklyChiralGroup_of_commGroup`, `not_isChiralWord_commutatorWord`, `ChiralWitnessGroup`, `chiralWitnessWord`, `isChiralWord_chiralWitnessWord`, `isChiralGroup_chiralWitnessGroup`, `isWeaklyChiralGroup_chiralWitnessGroup`, `swapInvAntiAut`, `negFirstAntiAut`, `isGammaChiralGroup_negFirstAntiAut`, `isWeaklyGammaChiralGroup_negFirstAntiAut` |
