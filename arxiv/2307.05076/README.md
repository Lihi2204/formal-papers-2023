# Incentive Engineering for Concurrent Games (`arxiv-2307.05076`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 (`v4.36.0`) formalization of Hyland, Gutierrez, and Wooldridge, *Incentive Engineering for Concurrent Games* (`arXiv:2307.05076`, TARK 2023), proved unconditionally under standard Lean axioms with zero `sorry` and zero megatheorem axioms.

## Source & Attribution

- **Title**: *Incentive Engineering for Concurrent Games*
- **Author(s)**: David Hyland, Julian Gutierrez, Michael Wooldridge
- **Copyright**: Copyright © 2023 David Hyland, Julian Gutierrez, Michael Wooldridge (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2307.05076 (`arXiv:2307.05076v1`); DOI: https://doi.org/10.4204/EPTCS.379.28
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Main Results

Every compiled theorem, proposition, and complexity claim in `main.tex` is formalized in `namespace Papers.arxiv_2307_05076`:

| Paper claim (`main.tex`) | Lean declaration | Module |
| :--- | :--- | :--- |
| **Theorem 1** (`thm:ne`, `main.tex:343-346`): `NE(𝒢⁰) ≠ ∅` is `2EXPTIME`-complete | `Papers.arxiv_2307_05076.neExistence_twoExpComplete` | `ENashUpperBoundPolyTime.lean` |
| **Theorem 2** (`thm:e-nashcomplexity`, `main.tex:398-406`): `E-Nash Implementation` is `2EXPTIME`-complete (general & static) | `Papers.arxiv_2307_05076.eNashImpl_twoExpComplete`, `Papers.arxiv_2307_05076.staticENashImpl_twoExpComplete` | `ENashUpperBoundPolyTime.lean` |
| **Proposition 1** (`observation:dynamic>static`, `main.tex:471-473, 537-546`): `∃ (𝒢, Υ), ANI(𝒢, Υ) ≠ ∅ ∧ StaticANI(𝒢, Υ) = ∅` | `Papers.arxiv_2307_05076.exists_ani_not_static_ani` | `DynamicVsStatic.lean` |
| **Proposition 2** (`prop:elimset`, `main.tex:482-484, 548-562`): eliminability of finite `X ⊆ Σ` via finite deviation graphs | `Papers.arxiv_2307_05076.eliminable_iff_exists_finite_deviationGraph` | `Elimination.lean` |
| **Theorem 3** (`thm:a-nashcharacterisation`, `main.tex:492-504`): `ANI(𝒢, Υ) ≠ ∅ ↔ ENI(𝒢, Υ) ≠ ∅ ∧ Eliminable 𝒢 (NE_{¬Υ}(𝒢⁰))` | `Papers.arxiv_2307_05076.ani_nonempty_iff` | `Elimination.lean` |
| **`A-Nash Implementation` lower bound** (`main.tex:506`): `A-Nash Implementation` is `2EXPTIME`-hard | `Papers.arxiv_2307_05076.aNashImpl_twoExpHard` | `Hardness.lean` |

Supporting results proved from scratch under standard Lean axioms include Chandra–Kozen–Stockmeyer `2EXPTIME = AEXPSPACE` (`TwoEXP_eq_AEXPSPACE`), Pnueli–Rosner `2EXPTIME`-hardness of 2-player finite-state LTL synthesis (`twoPlayerSynth_twoExpHard`), Vardi–Wolper LTL-to-NBW translation (`ltlToNBW_accepts_iff`), Safra–Piterman NBW-to-DPW determinization (`nbwToDPW_accepts_iff`), Zielonka's memoryless parity-game determinacy (`zielonka_determinacy`), and the polynomial-time executable double-exponential E-Nash decider (`decideENash_eq_true_iff`, `computableInPolyTime_decideENash`).

## Formalization Notes

- **Proposition 2 (`prop:elimset`, `main.tex:479, 482-484, 548-562`, `arXiv:2307.05076`)**: Section 4 defines an *observed deviation path* (`main.tex:478`) to account for strategy profiles that generate the same run, and the backward proof in the supplementary material (`main.tex:555`) uses longest *observed* deviation paths. However, the sentence immediately following (`main.tex:479`) defines a *deviation cycle* using only a literal (unobserved) deviation path $(\vec{\sigma}^1, \dots, \vec{\sigma}^m)$ with $\rho(\vec{\sigma}^1) = \rho(\vec{\sigma}^m)$. Under that literal definition, condition (2) of Proposition 2 is strictly too weak to imply eliminability: if a single agent has two disjoint edges $(\sigma_1, \sigma_2)$ and $(\sigma_3, \sigma_4)$ in $\Gamma$ where $\rho(\sigma_2) = \rho(\sigma_3)$ and $\rho(\sigma_4) = \rho(\sigma_1)$ (with $\sigma_1 \neq \sigma_4$ and $\sigma_2 \neq \sigma_3$ via redundant machine states), then $\Gamma$ has no literal deviation cycle at all yet induces a 2-step single-agent observed cycle, so $X = \{\sigma_1, \sigma_3\}$ is not eliminable. This is formalized by the public counterexample `Papers.arxiv_2307_05076.not_eliminable_of_literal_deviation_cycle_condition` (`Elimination.lean`), and Proposition 2 is proved in exact bidirectional form using observed deviation cycles (`Papers.arxiv_2307_05076.eliminable_iff_exists_finite_deviationGraph`, matching the authors' proof at `main.tex:555`).

## Architecture & Module Overview

- `Defs.lean` — LTL syntax/semantics, concurrent arenas, finite-state strategies, static and dynamic taxation schemes, liminf Cesàro run costs, lexicographic preferences, Nash equilibria, `ENI`, `StaticENI`, `ANI`, and `StaticANI`.
- `DynamicVsStatic.lean` — Figure 2(a)–(b) separation game and taxation scheme, proving **Proposition 1**.
- `Elimination.lean` — Deviation graphs, literal and observed deviation paths, eliminability, **Proposition 2**, the literal-cycle counterexample, and **Theorem 3**.
- `TwoExpTime.lean` — `TwoEXP`, `AEXPSPACE`, `TwoEXPHard`, `TwoEXPComplete`, `2EXPTIME = AEXPSPACE`, and the double-exponential unary-padding bridge on `Cslib`/`CslibFrontier`.
- `EncodedGames.lean` — Binary encodings `encFinGame`, `encFinGameGoal`, `encLTLNat`, encoded decision problems, and polynomial-time reductions.
- `SynthToNE.lean` — 2-player finite-state LTL synthesis and polynomial-time reduction to `NE(𝒢⁰) ≠ ∅`.
- `ATMToSynth.lean`, `ATMToSynthPolyTime.lean`, `HardnessBase.lean`, `HardnessTrace.lean`, `HardnessForward.lean`, `HardnessBackwardBase.lean`, `Hardness.lean` — Direct `AEXPSPACE → TwoPlayerSynth` reduction establishing `2EXPTIME`-hardness for LTL synthesis, `NE(𝒢⁰) ≠ ∅`, `E-Nash`, (static) `E-Nash Implementation`, and `A-Nash Implementation`.
- `Automata/LTLToNBW.lean`, `Automata/LTLToNBWPolyTime.lean` — Vardi–Wolper LTL-to-NBW translation and polynomial-time executable builder.
- `Automata/Piterman.lean`, `Automata/PitermanStep.lean`, `Automata/PitermanProof.lean`, `Automata/PolyTimeHelpers.lean`, `Automata/PitermanPolyTime.lean` — Safra–Piterman NBW-to-DPW determinization and polynomial-time executable builder.
- `Automata/ParityGames.lean`, `Automata/ParityGamesPolyTime.lean` — Zielonka memoryless parity-game determinacy and polynomial-time explicit-stack solver.
- `PunishmentGame.lean` — Two-half-step punishment parity games, escape strategies, and coalition punishing selectors.
- `ENashUpperBound.lean` — Product-graph lasso characterization `eNashProblem_iff_hasENashLasso`.
- `ENashDeciderBase.lean`, `ENashDecider.lean`, `ENashDeciderPolyTime.lean`, `ENashUpperBoundPolyTime.lean` — Executable double-exponential E-Nash decider, exactness proof, polynomial-time computability, and **Theorems 1 and 2**.
- `Witnesses.lean` — Concrete non-degenerate intended-domain witnesses for `FinGame`, `ConcurrentGame`, `ANI`/`ENI`/`Eliminable`, and `ParityGame`.
