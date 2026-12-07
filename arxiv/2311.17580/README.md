# Scaling entropy growth gap (`arXiv:2311.17580v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Georgii Veprev, *"Scaling entropy growth gap"* (`arXiv:2311.17580v1`, arXiv math.DS, 2023).

## Overview & Scope

Every definition, lemma, proposition, theorem, and corollary in the compiled source (`main.tex`, `arXiv:2311.17580v1`) is formalized inside `namespace Papers.arxiv_2311_17580` and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Scaling entropy & invariance (Section 1.1–1.3)**: measurable, summable, and admissible semimetrics, $\varepsilon$-entropy $\mathbb{H}_\varepsilon(X, \mu, \rho)$, Petrov–Zatitskiy upper and lower averaging lemmas (Lemmas 8 and 9), Zatitskiy's invariance theorem (Theorem 4), scaling entropy $\mathcal{H}(X, \mu, G, \lambda)$ (Definition 5), natural growth bounds $1 \precsim \mathcal{H}(\alpha, \lambda) \precsim |F_n|$ (Equation (5)), the scaling entropy growth gap property and Følner-sequence independence (Definition 6), and reduction from essentially faithful actions to ergodic essentially free actions (Proposition 7).
- **Infinite symmetric group $S_\infty$ (Section 2)**: $\varepsilon$-entropy lower bound for left-invariant semimetrics on $\mathrm{SL}(2, \mathbb{F}_q)$ via Gowers quasirandomness and triple-product growth (Proposition 10), $p$-cycle embeddings into $S_{m_q}$, double-logarithmic lower bound $\mathcal{H}(\alpha, \lambda) \succsim \log \log |S_{m_{p^{k+1}}}|$ (Equation (19)), and the scaling entropy growth gap for $S_\infty$ (Theorem 1).
- **Closure properties & applications (Sections 1 & 3)**: subgroup inheritance (Proposition 2), finite-index subgroup inheritance via two-sided Følner sequences and coinduced actions (Proposition 11), scaling entropy growth gap for the infinite alternating group $A_\infty$ (Corollary 12), closure of the non-gap class under direct products (Proposition 13), and the scaling entropy growth gap for the finitely generated amenable Houghton group $\mathcal{H}_2$ (Theorem 3).
- **Slow entropy characterization (Section 4.1)**: equivalence between the scaling entropy growth gap and uniform positivity of Katok–Thouvenot lower slow entropy $\underline{\mathrm{ent}}_{\mathbf{a}}(\alpha) > 0$ at a non-trivial scale (Proposition 14).

## Module Map

| Module | Source Coverage | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2311_17580/Semimetric.lean` | Section 1.1, Section 1.3 (Lemmas 8, 9) | `IsMeasurableSemimetric`, `IsAdmissibleSemimetric`, `epsEntropy`, `exists_epsEntropy_two_mul_sqrt_le_avg`, `epsEntropy_two_mul_sqrt_avg_le_two_mul_sum` |
| `Papers/arxiv_2311_17580/GeneratingSemimetric.lean` | Section 1.1 | `groupAvgSemimetric`, `IsGeneratingSemimetric`, `scalingEntropyFun`, `scalingDominates`, `scalingEquiv`, `ScalingClass` |
| `Papers/arxiv_2311_17580/ZatitskiyInvariance.lean` | Section 1.1 (Theorem 4) | `scalingDominates_scalingEntropyFun`, `scalingEquiv_scalingEntropyFun` |
| `Papers/arxiv_2311_17580/ScalingEntropy.lean` | Section 1.1 (Def. 5, Eq. (5)), Section 1.2 (Def. 6) | `scalingEntropy`, `one_le_scalingEntropy`, `scalingEntropy_le_card`, `HasScalingEntropyGap`, `HasScalingEntropyGapGroup` |
| `Papers/arxiv_2311_17580/ErgodicClosure.lean` | Section 1.2 (Proposition 7) | `IsEssentiallyFaithful`, `scalingEntropy_pi_nat_eq`, `hasScalingEntropyGap_of_ergodic_essentiallyFree` |
| `Papers/arxiv_2311_17580/LinearGroupBound.lean` | Section 2 (Proposition 10) | `sl2_epsEntropy_ge`, `sl2TauOne`, `sl2TauTwo`, `log_log_card_perm_le_epsEntropy_groupAvg_cutSemimetric` |
| `Papers/arxiv_2311_17580/SymmetricGroup.lean` | Section 1 (Theorem 1), Section 2 (Eq. (19)) | `finitarySymFolnerSeq`, `finitary_sym_scalingEntropy_ge_log_log`, `hasScalingEntropyGapGroup_finitary_int` |
| `Papers/arxiv_2311_17580/SubgroupClosure.lean` | Section 1 & 3 (Propositions 2, 13) | `hasScalingEntropyGapGroup_of_injective`, `hasScalingEntropyGapGroup_of_subgroup`, `not_hasScalingEntropyGapGroup_prod` |
| `Papers/arxiv_2311_17580/FiniteIndexClosure.lean` | Section 3 (Proposition 11) | `hasScalingEntropyGapGroup_of_finiteIndex` |
| `Papers/arxiv_2311_17580/HoughtonAmenability.lean` | Section 1 ($\mathcal{H}_2$ structure) | `isElementaryAmenable_houghtonGroup`, `hasFoelnerSets_houghtonGroup`, `houghtonRaySetTwoEquivInt`, `finitaryIntToHoughtonTwoHom` |
| `Papers/arxiv_2311_17580/Applications.lean` | Section 1 (Theorem 3), Section 3 (Corollary 12) | `hasScalingEntropyGapGroup_houghtonGroup_two`, `exists_fg_amenable_hasScalingEntropyGapGroup`, `hasScalingEntropyGapGroup_finitaryAlternating_int` |
| `Papers/arxiv_2311_17580/SlowEntropy.lean` | Section 4.1 (Proposition 14) | `IsHammingBallCover`, `IsNontrivialSlowScale`, `lowerSlowEntropy`, `hasScalingEntropyGapGroup_iff_exists_isNontrivialSlowScale` |

## Reusable `PaperLib` Modules

- `PaperLib/GroupTheory/Quasirandom/Basic.lean`: Gowers quasirandom finite groups (`Group.HasMinRepDim`), spectral convolution bounds, triple-product covering (`Group.HasMinRepDim.mul_mul_eq_univ`), and all-characteristic Jordan–Schur lower bounds for $\mathrm{SL}(2, k)$.
- `PaperLib/Dynamics/Ergodic/AmenableDecomposition.lean`: discrete left, right, and two-sided Følner sequences (`Group.IsBiFoelnerSeq`, `Group.exists_isBiFoelnerSeq`), ergodic decomposition for countable amenable group actions (`MeasureTheory.exists_ergodicDecomposition_countable_amenable`), and Bernoulli shifts (`MulAction.bernoulliUnitMeasure`).

## Formalization Notes

- **Non-Dirac guard in Equation (5)**: The lower bound $1 \precsim \mathcal{H}(X, \mu, G, \lambda)$ (`one_le_scalingEntropy` in `ScalingEntropy.lean`) carries the explicit non-point-mass hypothesis `∀ x : X, μ {x} < 1` (which fails for a one-point Dirac probability measure where $\mathbb{H}_\varepsilon = 0$, and holds automatically for essentially free actions of infinite groups in `one_le_scalingEntropy_of_isEssentiallyFree`).
- **Countable discrete amenable groups**: Group-level statements (`HasScalingEntropyGapGroup`, Propositions 2, 7, 11, 13, 14, Theorem 3, and Corollary 12) formalize amenability of countable discrete groups via `Countable G` and `TauCeti.HasFoelnerSets G` (existence of left Følner sequences).
- **Proposition 10 proved directly**: In `LinearGroupBound.lean` and `SL2Quasirandom.lean`, the $\delta$-entropy lower bound for left-invariant measurable semimetrics on $\mathrm{SL}(2, \mathbb{F}_q)$ is proved completely from scratch over arbitrary finite fields (including characteristic $2$) via Frobenius representation-dimension bounds and Gowers's triple-product expansion lemma, rather than assumed from `[Vep22]`.
- **Katok–Thouvenot slow entropy (Section 4.1, Proposition 14)**: In `SlowEntropy.lean`, a non-trivial slow-entropy scale `a : ℕ → ℝ → ℝ` (`IsNontrivialSlowScale`) is positive, monotone non-decreasing in the growth-rate parameter `t > 0`, and diverges to `+∞` as `n → ∞` for every `t > 0` (covering exponential scales $2^{t \varphi(n)}$, polynomial scales $(n + 2)^t$, and stretched-exponential scales $\exp((n + 2)^t)$), and `lowerSlowEntropyPart` formalizes $\lim_{\varepsilon \to 0^+} \sup \{ t > 0 : \liminf_{n \to \infty} S_P(F_n, \varepsilon) / a_n(t) > 0 \}$ in `ℝ≥0∞`.

## Source & Attribution

- **Title**: *Scaling entropy growth gap*
- **Author(s)**: Georgii Veprev
- **Copyright**: Copyright © 2023 Georgii Veprev (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2311.17580 (`arXiv:2311.17580v1`); arXiv math.DS (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
