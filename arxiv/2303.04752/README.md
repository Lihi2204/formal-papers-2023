# Eve, Adam and the Preferential Attachment Tree (`arXiv:2303.04752`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Eve, Adam and the Preferential Attachment Tree* by Alice Contat, Nicolas
Curien, Perrine Lacroix, Etienne Lasalle, and Vincent Rivoirard (`arXiv:2303.04752`), proved
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Eve, Adam and the Preferential Attachment Tree*
- **Author(s)**: Alice Contat, Nicolas Curien, Perrine Lacroix, Etienne Lasalle, Vincent Rivoirard
- **Copyright**: Copyright © 2024 Alice Contat, Nicolas Curien, Perrine Lacroix, Etienne Lasalle, Vincent Rivoirard (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2303.04752 (`arXiv:2303.04752v2`); DOI: https://doi.org/10.1007/s00440-023-01253-1; Probability Theory and Related Fields
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All compiled definitions, lemmas, propositions, and theorems from `adam_BA.tex`
(including both special cases of Peköz–Röllin–Ross's limiting degree characterization) are
formalized in Lean 4.

## Section-to-Module Mapping

| Paper Section / Statement | Lean Module(s) | Main Declarations |
|:--- |:--- |:--- |
| Introduction & Renormalization | `Defs.lean`, `MartingaleLaws.lean` | `BAHistory`, `baMeasure`, `baTree`, `baAlpha`, `baRenormDegree`, `baLimitDegree`, `ae_forall_tendsto_baLimitDegree` |
| Section 1: Definition of the $\varepsilon$-packet | `Defs.lean` | `baPacket`, `baTheoremPacket`, `baPacket_map`, `baTheoremPacket_map` |
| Section 2.1: Densities & Lemma 1 | `Defs.lean`, `Distributions.lean`, `LimitLaws.lean` | `ggMeasure`, `adamEveLimitMeasure`, `lem_limit_degree_distribution`, `baMeasure_adam_eve_not_in_limit_packet_eq` |
| Section 2.1: Lemma 2 | `AdamEveLimits.lean` | `lem_control_limit_degree_target`, `target_adam_eve_not_in_limit_packet_le` |
| Section 2.2: Proposition 2 | `StochasticDomination.lean`, `AdamInPacket.lean` | `supermartingale_exists_ge_three_mul_le`, `measureReal_exists_adamEveNotInPacketAt_le`, `prop_adam_in_the_packet` |
| Section 3.1: Lemma 3 & Lemma 4 | `LimitLaws.lean`, `DegreeTails.lean`, `DegreeDeviations.lean` | `lem_lawdi`, `law_baLimitDegree_eq`, `target_limit_degree_tail_le`, `target_cond_limit_degree_paley_zygmund`, `lem_dev_degree` |
| Section 3.2 & Section 1: Proposition 3 & Theorem 1 | `StochasticDomination.lean`, `DegreeDeviations.lean`, `PacketSize.lean` | `measureReal_sum_ge_le_poissonMeasure_of_independent`, `prop_size_packet`, `theo_main_result_baTheoremPacket`, `theo_main_result`, `baTree_three_packet_witness` |

## Formalization Notes

- **Single-vertex tree (`n = 1`) boundary convention**: In the source paper, Theorem 1, Proposition 2, and Proposition 3 quantify over all $n \geq 1$, while the literal $\varepsilon$-packet definition requires an incident edge $j \sim i$, which is vacuous on the single-vertex tree $T(1)$ (where `baPacket ε (baTree ω 1)` is empty). To state the $n \geq 1$ quantification uniformly, `baTheoremPacket ε G` returns `Finset.univ` when `Fintype.card V ≤ 1` and agrees with `baPacket ε G` for all `Fintype.card V ≥ 2`.
