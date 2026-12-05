# Game semantics for the constructive $\mu$-calculus

Lean 4 (`v4.36.0`, `module` system) formalization of Leonardo Pacheco's preprint *"Game semantics for the constructive $\mu$-calculus"* (`arXiv:2308.16697v1`), constructed under `namespace Papers.arxiv_2308_16697` and exported via `Papers/arxiv_2308_16697.lean`.

All modules compile with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and no external or unproved axioms.

## Formalization Notes

The notes below record mathematical discrepancies identified during formalization of Leonardo Pacheco's *"Game semantics for the constructive $\mu$-calculus"* (`arXiv:2308.16697v1`, compiled source `mu-game-semantics.tex`). Each entry cites the exact compiled location and version (`arXiv:2308.16697v1`), summarizes the discrepancy, identifies the compiling Lean counterexample constructed on genuine `CKModel` / `IS5Model` instances satisfying all standing assumptions of the paper, and points to the sharp amended Lean theorem proved under standard Lean axioms.

---

### 1. Fallible-World Negation and Diamond Semantics vs. Theorem 2 ($\mathsf{CK}$ Soundness/Completeness)

- **Source location**: `mu-game-semantics.tex` (`arXiv:2308.16697v1`), Section 2, Semantics (`L213`, `L215`) and Theorem 2 (Mendler–de Paiva, `L289–291`).
- **Note**: The literal valuation clauses on `L213` and `L215` define
  $$\|\neg\varphi\|^M = \{w \mid \forall v,\ w \preceq v \implies v \notin \|\varphi\|^M\},$$
  $$\|\Diamond\varphi\|^M = \{w \mid \forall v,\ w \preceq v \implies \exists u,\ v R u \land u \in \|\varphi\|^M\}$$
  without exempting fallible worlds $v \in W^\bot$. When $W^\bot \neq \emptyset$, fallible worlds need not satisfy $\neg P$ or $\Diamond P$ under these literal clauses (`Formula.truthSet`), breaking the invariant $W^\bot \subseteq \|\varphi\|^M$ and rendering the $\mathsf{CK}$-theorems $\bot \to \neg P$ and $\bot \to \Diamond P$ unsound over fallible $\mathsf{CK}$-models, contrary to Theorem 2 (`L289–291`).
- **Lean counterexamples**:
  - `Papers/arxiv_2308_16697/CKCompleteness.lean`: `oneWorldFallibleCKModel`, `ckProvable_bot_imp_neg_and_dia`, and `not_sound_truthSet_oneWorldFallible` (exhibiting a valid 1-world fallible `CKModel` on which both closed $\mathsf{CK}$-theorems $\bot \to \neg P$ and $\bot \to \Diamond P$ fail under `Formula.truthSet`).
  - `Papers/arxiv_2308_16697/Models.lean`: `exampleFallibleCKModel` and `exampleFallibleCKModel_truthSet_vs_truthSetMdP` (2-world fallible `CKModel` separating literal `Formula.truthSet` from Mendler–de Paiva semantics `Formula.truthSetMdP` on $\neg P$).
- **Amended statements**:
  - `Papers/arxiv_2308_16697/Models.lean`: `Formula.truthSetMdP` (Mendler–de Paiva semantics exempting $v \in W^\bot$ in the $\neg$ and $\Diamond$ clauses), agreeing with `Formula.truthSet` whenever $W^\bot = \emptyset$ (`Formula.truthSet_eq_truthSetMdP_of_fallible_eq_empty`).
  - `Papers/arxiv_2308_16697/CKCompleteness.lean`: `CKProvable.sound_truthSetMdP`, `ck_completeness_truthSetMdP`, and `ck_completeness_truthSetMdP_of_isClosed` (and `CKProvable.sound_truthSet_of_fallible_eq_empty` for literal semantics on fallible-free models).

---

### 2. Evaluation-Game Equivalence on Fallible $\mathsf{CK}$-Models (Table 1 and Theorem 8)

- **Source location**: `mu-game-semantics.tex` (`arXiv:2308.16697v1`), Section 3, Table 1 (`L477`), `L483`, and Theorem 8 (`\label{thm::corectness-game-semantics}`, `L584–592`).
- **Note**: Table 1 (`L477`) and `L483` make every position $\langle v, \psi, \mathsf{Q}\rangle$ with $v \in W^\bot$ terminal and owned by $\mathsf{R}$, so player $\mathsf{I}$ wins at every fallible world $v \in W^\bot$. Consequently, at a non-fallible world $w_0$ with $w_0 \preceq v \in W^\bot$, player $\mathsf{II}$ (acting as $\mathsf{R}$ at $\langle w_0, \neg P, \mathsf{V}\rangle$) can move to $\langle v, P, \mathsf{R}\rangle$ where $\mathsf{I}$ plays $\mathsf{R}$ at $v \in W^\bot$ and immediately loses, giving $\mathsf{II}$ a winning strategy for $\neg P$ at $w_0$. Thus, when $W^\bot \neq \emptyset$, game winning positions (`P1HasWinningStrategy`) disagree both with `Formula.truthSet` (at $v \in W^\bot$) and with `Formula.truthSetMdP` (at $w_0 \preceq v \in W^\bot$ for $\neg P$).
- **Lean counterexample**:
  - `Papers/arxiv_2308_16697/GameSemantics.lean`: `exampleFallibleCKModel_game_vs_truthSet_and_truthSetMdP` on `exampleFallibleCKModel` with the closed well-named formula $\neg P$.
- **Amended statements**:
  - `Papers/arxiv_2308_16697/GameRuns.lean` and `Papers/arxiv_2308_16697/GameSemantics.lean`: `gameTruthSet`, `p1HasWinningStrategy_iff_mem_gameTruthSet`, and `p2HasWinningStrategy_iff_notMem_gameTruthSet` give exact game-Kripke equivalence across all `CKModel`s, while `evalGame_correct_of_fallible_eq_empty`, `evalGame_correct_mdp_of_fallible_eq_empty`, and `evalGame_correct_is5` recover Theorem 8 for both `Formula.truthSet` and `Formula.truthSetMdP` whenever $W^\bot = \emptyset$ (in particular on all `IS5Model`s).

---

### 3. Unrestricted Two-Step Modal Collapse (Lemma 11 and Lemma 16)

- **Source location**: `mu-game-semantics.tex` (`arXiv:2308.16697v1`), Section 4, Lemma 11 (`\label{lem::intuitionistic-eta_x-varphi_equiv_varphi2}`, `L812–819`), and Section 5, Lemma 16 (`\label{lem::provable_collapse}`, `L974–977`).
- **Discrepancies**:
  1. **Swapped $\top/\bot$ constants (`L817`)**: The displayed equation asserts $\|\mu X.\varphi\|^M = \|\varphi(\varphi(\top))\|^M$ and $\|\nu X.\varphi\|^M = \|\varphi(\varphi(\bot))\|^M$, swapping $\top$ and $\bot$. For $\varphi := X$, this already fails on a 1-world $\mathsf{IS5}$-model.
  2. **Failure of corrected two-step collapse outside sharp path classes**: Even after replacing $(\top, \bot)$ by $(\bot, \top)$ for $(\mu, \nu)$, two-step collapse fails for:
     - single-occurrence $\nu$-templates with $X$ inside an implication antecedent (even avoiding double-negation or guarded under $\Box$);
     - single-occurrence $\mu$-templates satisfying `Formula.VarPosNonNegCtx` (avoiding $\neg$ and implication antecedents), such as $P \to \Diamond X$;
     - multi-occurrence $\mu$-templates even on finite classical $\mathsf{S5}$-models;
     - pure-positive ($\neg,\to$-free `Formula.IsPosModalOnly`) single-occurrence $\mu$-templates nesting two boxes, such as $\phi_{\mathrm{pos}} := \Box(P_0 \lor (P_1 \land \Box(P_2 \lor X)))$, whose approximants can require arbitrarily many finite steps $k+2$ on finite triangular $\mathsf{IS5}$-models.
  The same countermodels refute the corresponding unrestricted syntactic two-step equivalences in $\mu\mathsf{IS5}$ (Lemma 16). In the proof of Lemma 11 (`L850–857`), Case 2 assumes a single transition from the initial modal template $\alpha(\triangle\beta(X))$ to $\triangle\beta$, which overlooks branching and nested transitions across $\to$, $\land$/$\Box$, or multiple boxes.
- **Lean counterexamples**:
  - `Papers/arxiv_2308_16697/CollapseDisproofs.lean`:
    - `oneWorldIS5Model`, `disproof_twoStep_literal_top_bot_swap` (literal $\top/\bot$ swap);
    - `grid2x3IS5Model`, `disproof_twoStep_nu_imp` (3-step $\nu$-failure for $(\Box(X \to P_0) \lor P_1) \to P_2$);
    - `grid2x2IS5Model`, `disproof_twoStep_mu_negImp` (3-step $\mu$-failure for $(\Diamond X \to P) \to P$);
    - `fin4ImpDiaIS5Model`, `disproof_twoStep_mu_varPosNonNegCtx` (3-step $\mu$-failure for $P \to \Diamond X$, satisfying `VarPosNonNegCtx`);
    - `fin3S5Model`, `disproof_twoStep_s5_multiOcc` (3-step $\mu$-failure with multiple occurrences on a classical $\mathsf{S5}$-model);
    - `triangleIS5Model`, `disproof_twoStep_posModal`, and `disproof_unbounded_posModal` (2-step and unbounded $k$-step failure for pure-positive single-occurrence `phiPos`).
  - `Papers/arxiv_2308_16697/MuIS5.lean`: `disproof_muIS5TwoStep_literal_top_bot_swap`, `disproof_muIS5TwoStep_mu_varPosNonNegCtx`, `disproof_muIS5TwoStep_nu_imp`, and `disproof_muIS5TwoStep_posModal` (syntactic non-provability in `MuIS5Provable`).
- **Amended statements**:
  - `Papers/arxiv_2308_16697/CollapseRepaired.lean`: `is5_nu_twoStep_collapse_set`, `is5_nu_twoStep_collapse` (requiring `IsModal`, `SingleVarOcc x`, `VarPosNonNegCtx x`, and persistent free-variable valuations); `is5_mu_twoStep_collapse_of_diaPathPos`, `is5_mu_twoStep_collapse_of_oneModPathPos`, and `is5_mu_twoStep_collapse` (requiring `IsModal`, `SingleVarOcc x`, `DiaPathPos x ∨ OneModPathPos x`, and persistent free-variable valuations).
  - `Papers/arxiv_2308_16697/MuIS5.lean`: `muIS5_nu_twoStep_collapse` and `muIS5_mu_twoStep_collapse`.

---

### 4. Unrestricted Modal Collapse and Completeness Scope (Theorems 12, 17, 13 and Lemma 21)

- **Source location**: `mu-game-semantics.tex` (`arXiv:2308.16697v1`), Section 4, Theorem 12 (`\label{thm::the_collapse}`, `L871–874`), and Section 5, Theorem 13 (`\label{thm::completeness-muisf}`, `L897–900`, `L1216–1222`), Theorem 17 (`\label{thm::the_provable-collapse_for_CS5}`, `L992–996`), and Lemma 21 (`\label{lem::truth-lemma}`, `L1198–1211`).
- **Note**: Over $\mathsf{IS5}$-models, constructive $\mu$-formulas do not collapse in general to modal formulas—even when restricted to closed, well-formed, guarded, single-occurrence formulas, and even in the pure-positive (`IsPosModal`) fragment. Both $\mu X.\Diamond(P \to X)$ and the pure-positive formula $\mu X.\Box(P_0 \lor (P_1 \land \Box(P_2 \lor X)))$ fail to be globally or pointwise equivalent over $\mathsf{IS5}$-models to any closed modal formula (even allowing $\to$ and $\neg$), and consequently cannot be provably equivalent in $\mu\mathsf{IS5}$ to any modal formula. Thus the collapse-based proofs of the fixed-point cases of Lemma 21 (`L1198–1211`) and Theorem 13 (`L897–900`) establish the Truth Lemma on $M_c$ and completeness for collapsible formulas (`Formula.IsCollapsible`), while completeness of full $\mu\mathsf{IS5}$ for arbitrary closed $\mu$-formulas does not follow from this argument.
- **Lean counterexamples**:
  - `Papers/arxiv_2308_16697/CollapseDisproofs.lean`:
    - `chainLadderIS5Model`, `phiNegImp`, `not_isModal_global_collapse_is5`, and `not_isModal_collapse_is5` (counterexample to global and pointwise modal equivalence of $\mu X.\Diamond(P \to X)$ over `IS5Model`s by finite-depth simulation between `DownChain` and `ℕ ⊕ₗ DownChain`);
    - `triChainIS5Model`, `phiPosMu`, `not_isModal_global_collapse_is5_posModal`, and `not_isModal_collapse_is5_posModal` (counterexample to global and pointwise modal equivalence of pure-positive `phiPosMu` over `IS5Model`s by finite-depth simulation between `DownChain` and `ℤ ⊕ₗ DownChain`).
  - `Papers/arxiv_2308_16697/MuIS5.lean`: `disproof_muIS5Collapse_phiNegImp` and `disproof_muIS5Collapse_phiPosMu`.
- **Amended statements**:
  - `Papers/arxiv_2308_16697/CollapseRepaired.lean`: `Formula.HasNoFixAbove`, `Formula.IsCollapsible`, `Formula.collapseToModal`, `is5_collapsible_to_isModal`, `is5_collapsible_to_isModal_of_isClosed`, and `example_isCollapsible_benchmark`.
  - `Papers/arxiv_2308_16697/MuIS5.lean` and `Papers/arxiv_2308_16697/MuIS5Canonical.lean`: `MuIS5Provable.collapsible_biimp_of_uniqueBinders`, `MuIS5Provable.collapsible_biimp_of_isClosed`, `canonicalMuIS5Model_truthSet_collapsible_iff`, `canonicalIS5Model_truthSet_collapsible_iff`, `muIS5Provable_iff_is5Provable_collapseToModal`, `muIS5_completeness_collapsible`, and `example_muIS5_collapsible_benchmark`.

---

### 5. Canonical $\Box$-Step in the Truth Lemma (Lemma 21)

- **Source location**: `mu-game-semantics.tex` (`arXiv:2308.16697v1`), Section 5, Lemma 21 (`\label{lem::truth-lemma}`, `L1161–1172`).
- **Note**: In the $\Box\psi \notin \Gamma$ case of the canonical Truth Lemma, `L1162` sets $\Sigma := \Gamma^\Box$ directly and asserts that $\Sigma$ is a theory (a world of $M_c$) with $\Gamma \equiv_c \Sigma$. In general, $\Gamma^\Box$ need not satisfy the disjunction property (primality), and even more strongly, for a $\mu\mathsf{IS5}$-theory (or modal $\mathsf{IS5}$-theory) $\Gamma$ with $\Box P \notin \Gamma$, there may exist no $\mu\mathsf{IS5}$-theory (respectively $\mathsf{IS5}$-theory) $T$ with $\Gamma^\Box \subseteq T \subseteq \Gamma^\Diamond$ omitting $P$. To construct a canonical witness with $\Gamma \preceq_c \Delta \equiv_c \Sigma$ and $\psi \notin \Sigma$, one must extend $\Gamma^\Box$ to a prime theory $\Sigma$ omitting $\psi$ and simultaneously construct a prime extension $\Delta \supseteq \Gamma$ with $\Delta \equiv_c \Sigma$.
- **Lean counterexamples**:
  - `Papers/arxiv_2308_16697/MuIS5Canonical.lean`: `counterexampleMuIS5Theory` (a world of $M_c$), `counterexampleMuIS5Theory_isMuIS5Theory`, `counterexample_muIS5_box_or_mem` ($\Box(P \lor Q) \in \Gamma$ while $\Box P, \Box Q \notin \Gamma$), `counterexample_muIS5_boxSet_not_prime`, and `counterexample_no_rel_muIS5Theory_omits_true` (proving no $\mu\mathsf{IS5}$-theory $T$ with $\Gamma^\Box \subseteq T \subseteq \Gamma^\Diamond$ can omit $P$).
  - `Papers/arxiv_2308_16697/IS5Completeness.lean`: `counterexampleModel` (4-world `IS5Model`), `counterexampleTheory`, `counterexample_box_or_mem`, `counterexample_boxSet_not_prime`, and `counterexample_no_rel_theory_omits_true` (modal-fragment analog).
- **Amended statements**:
  - `Papers/arxiv_2308_16697/MuIS5Canonical.lean`: `muIS5_truthLemma_box_witness`, `canonicalMuIS5Model_truthSet_modal_iff`, `canonicalMuIS5Model_truthSet_collapsible_iff`, and `muIS5_completeness_collapsible`.
  - `Papers/arxiv_2308_16697/IS5Completeness.lean`: `truthLemma_box_witness`, `canonicalIS5Model_truthSet_iff`, `is5_completeness`, and `is5_completeness_closed`.

## Source & Attribution

- **Title**: *Game semantics for the constructive $\mu$-calculus*
- **Author(s)**: Leonardo Pacheco
- **Copyright**: Copyright © 2023 Leonardo Pacheco (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2308.16697 (`arXiv:2308.16697v1`); arXiv math.LO (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Truthful Summary

- **Sections 1–3 (Syntax, Bi-Relational Semantics, $\mathsf{CK}$/$\mathsf{IS5}$ Completeness, and Game Semantics)**: Formalized in full.
  - Because the literal negation and diamond clauses in Section 2 do not preserve fallible worlds when $W^\bot \neq \emptyset$, Mendler–de Paiva completeness is proved for the fallible-preserving semantics `Formula.truthSetMdP` (`ck_completeness_truthSetMdP`), together with a one-world counterexample (`not_sound_truthSet_oneWorldFallible`) under literal `Formula.truthSet`.
  - Evaluation-game positional determinacy (`evalGame_determined`) holds over all $\mathsf{CK}$-models, and game winning strategies coincide exactly with `gameTruthSet` across all $\mathsf{CK}$-models (`p1HasWinningStrategy_iff_mem_gameTruthSet`) and with both `Formula.truthSet` and `Formula.truthSetMdP` whenever $W^\bot = \emptyset$ (`evalGame_correct_of_fallible_eq_empty`, `evalGame_correct_mdp_of_fallible_eq_empty`), in particular on all $\mathsf{IS5}$-models (`evalGame_correct_is5`). An explicit witness (`exampleFallibleCKModel_game_vs_truthSet_and_truthSetMdP`) separates game winning positions from both `Formula.truthSet` and `Formula.truthSetMdP` when $W^\bot \neq \emptyset$.
  - Ono–Fischer Servi completeness for $\mathsf{IS5}$ (`is5_completeness`, `is5_completeness_closed`) is proved via a repaired canonical Truth Lemma (`canonicalIS5Model_truthSet_iff`), alongside a 4-world counterexample (`counterexampleModel`, `counterexample_boxSet_not_prime`, `counterexample_no_rel_theory_omits_true`) showing that the canonical $\Box$-step cannot set $\Sigma := \Gamma^\Box$ without extending $\Gamma$.
- **Sections 4–5 (Collapse over $\mathsf{IS5}$ and $\mu\mathsf{IS5}$)**: The unrestricted two-step collapse, unrestricted semantic modal collapse over $\mathsf{IS5}$-models, and unrestricted provable collapse in $\mu\mathsf{IS5}$ do not hold as stated in `arXiv:2308.16697v1`.
  - `CollapseDisproofs.lean` and `MuIS5.lean` provide explicit semantic countermodels and syntactic disproofs refuting the swapped $\top/\bot$ two-step equation, un-swapped two-step $\nu$/$\mu$-collapse outside their sharp path classes (including pure-positive `IsPosModalOnly` formulas with unbounded iteration depth), and general modal collapse—even for closed, guarded, pure-positive single-occurrence formulas (`not_isModal_collapse_is5`, `not_isModal_collapse_is5_posModal`, `disproof_muIS5Collapse_phiNegImp`, `disproof_muIS5Collapse_phiPosMu`).
  - `MuIS5Canonical.lean` defines prime consistent $\mu\mathsf{IS5}$-theories (`IsMuIS5Theory`) and the canonical $\mu\mathsf{IS5}$-model $M_c$ (`canonicalMuIS5Model`), proving Lemmas 18, 19, and 20 unconditionally on $M_c$.
  - `CollapseRepaired.lean`, `MuIS5.lean`, and `MuIS5Canonical.lean` formalize the sharp repaired two-step collapse lemmas (`is5_nu_twoStep_collapse`, `is5_mu_twoStep_collapse`, `muIS5_nu_twoStep_collapse`, `muIS5_mu_twoStep_collapse`), the repaired Truth Lemma on $M_c$ (`canonicalMuIS5Model_truthSet_collapsible_iff`), and the recursive modal collapse and $\mu\mathsf{IS5}$ completeness theorem (`is5_collapsible_to_isModal`, `MuIS5Provable.collapsible_biimp_of_isClosed`, `muIS5_completeness_collapsible`) for the closed collapsible fragment `Formula.IsCollapsible`. Completeness of full $\mu\mathsf{IS5}$ beyond `Formula.IsCollapsible` does not follow from the collapse reduction.

## Module Overview

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2308_16697/Syntax.lean` | Constructive $\mu$-formulas (`Formula`), syntactic polarity (`OccursPos`, `OccursNeg`), `IsModal`, `IsWf`, `IsGuarded`, `UniqueBinders`, `HasSingleBoundOcc`, `IsWellNamed`, path predicates (`SingleVarOcc`, `VarPosNonNegCtx`, `DiaPathPos`, `OneModPathPos`), capture-avoiding `subst`, `mapProp`. |
| `Papers/arxiv_2308_16697/Models.lean` | Bi-relational `CKModel`, literal (`truthSet`) and Mendler–de Paiva (`truthSetMdP`) semantics, polarity monotonicity, ordinal approximants (`lfpApprox`, `gfpApprox`), stabilization, `IS5Model`, classical $\mathsf{S5}$ embedding (`ofClassicalS5`), confluence equivalence, `compRel_trans`, and modal saturation lemmas. |
| `Papers/arxiv_2308_16697/CKCompleteness.lean` | Hilbert calculus `CKProvable`, deduction theorem, soundness under `truthSetMdP`, one-world fallible counterexample under `truthSet`, prime $\mathsf{CK}$-theories, canonical $\mathsf{CK}$-model, and completeness. |
| `Papers/arxiv_2308_16697/IS5Completeness.lean` | Hilbert calculus `IS5Provable`, soundness, modal canonical model `canonicalIS5Model`, equivalence & backward confluence, 4-world $\Gamma^\Box$ counterexample, repaired modal Truth Lemma, and Ono–Fischer Servi completeness. |
| `Papers/arxiv_2308_16697/GameArena.lean` | Game roles, players, main and auxiliary positions, `EvalStep`, `IsTerminal`, `EvalGame`, fixed-point enumeration `fixOpsList`, and role invariance (`prop_role_invariant`). |
| `Papers/arxiv_2308_16697/GameRuns.lean` | Finite/infinite `Run`s, unique outermost infinitely often regenerated fixed points, `PlayerWinsRun`, mutual exclusivity (`not_both_winning_strategies`), and `gameTruthSet`. |
| `Papers/arxiv_2308_16697/GameSignatures.lean` | Lexicographic ordinal signatures (`Sig`, `sigLt`, `sigPrefixLt`), opponent-indexed `envPrefix`, minimal witness signatures `sigOf`, and non-fixed-point step preservation. |
| `Papers/arxiv_2308_16697/GameSemantics.lean` | Winning strategy construction, positional determinacy (`evalGame_determined`), game-Kripke correctness, non-modal fixed-point witness, and fallible-world separation witness. |
| `Papers/arxiv_2308_16697/CollapseRepaired.lean` | Sharp two-step $\nu$/$\mu$-collapse, `Formula.IsCollapsible`, `Formula.collapseToModal`, bottom-up collapse over `IS5Model`, and non-vacuity benchmark. |
| `Papers/arxiv_2308_16697/CollapseDisproofs.lean` | Semantic countermodels for two-step collapse (`oneWorldIS5Model`, `grid2x2IS5Model`, `fin4ImpDiaIS5Model`, `grid2x3IS5Model`, `fin3S5Model`, `triangleIS5Model`) and full non-collapsibility (`chainLadderIS5Model`, `triChainIS5Model`). |
| `Papers/arxiv_2308_16697/MuIS5.lean` | Hilbert calculus `MuIS5Provable`, soundness, provable monotonicity, syntactic disproofs of unrestricted collapse, and sharp repaired provable collapse on `Formula.IsCollapsible`. |
| `Papers/arxiv_2308_16697/MuIS5Canonical.lean` | Prime consistent $\mu\mathsf{IS5}$-theories (`IsMuIS5Theory`), canonical $\mu\mathsf{IS5}$-model $M_c$ (`canonicalMuIS5Model`), unconditional Lemmas 18–20, 4-world $\mu\mathsf{IS5}$ counterexample, repaired Truth Lemma on $M_c$, and completeness on closed collapsible formulas. |

## Source-to-Lean Correspondence

All references correspond to compiled material in `mu-game-semantics.tex` (`arXiv:2308.16697v1`).

| Paper item (location) | Formalization & status |
|:--- |:--- |
| Definition 1 (`L158–169`, polarity) | `OccursPos`, `OccursNeg`, `OccursPos.of_not_free` (`Syntax.lean`) |
| Syntax, guardedness, well-namedness (`L175–187`) | `Formula.IsModal`, `Formula.IsWf`, `Formula.IsClosed`, `Formula.IsGuarded`, `Formula.UniqueBinders`, `Formula.HasSingleBoundOcc`, `Formula.IsWellNamed` (`Syntax.lean`) |
| Definition 2 (`L190–218`, $\mathsf{CK}$-models & semantics) | `CKModel`, `CKModel.setEnv`, `Formula.truthSet`, `Formula.truthSetMdP` (`Models.lean`) |
| Proposition 1 (`\label{prop::monotoness_of_Gamma_varphi}`, `L224–258`) | `Formula.truthSet_mono_of_occursPos`, `Formula.truthSet_anti_of_occursNeg`, `Formula.truthSetMdP_mono_of_occursPos`, `Formula.truthSetMdP_anti_of_occursNeg` (`Models.lean`) |
| Definition 3 (`L265–275`, ordinal approximants) | `lfpApprox`, `gfpApprox`, `exists_lfpApprox_eq_lfp`, `exists_gfpApprox_eq_gfp` (`Models.lean`) |
| Theorem 2 (`L289–291`, Mendler–de Paiva $\mathsf{CK}$) | `CKProvable.sound_truthSetMdP`, `ck_completeness_truthSetMdP`, `ck_completeness_truthSetMdP_of_isClosed` (`CKCompleteness.lean`; literal `truthSet` disproved on fallible models by `not_sound_truthSet_oneWorldFallible`) |
| Definition 4 (`L309–315`, $\mathsf{IS5}$-models) | `IS5Model` (`Models.lean`) |
| Theorem 3 (`L346–348`, Ono–Fischer Servi $\mathsf{IS5}$) | `IS5Provable.sound`, `is5_completeness`, `is5_completeness_closed` (`IS5Completeness.lean`) |
| Lemma 4 (`\label{lem::transitiveness-is5}`, `L351–360`) | `IS5Model.compRel_trans` (`Models.lean`) |
| Proposition 5 (`\label{prop::confluences-are-equivalent}`, `L363–374`) | `CKModel.isForwardConfluent_iff_isBackwardConfluent` (`Models.lean`) |
| Section 3.1 (`L404–509`, Table 1, game rules & runs) | `Position`, `Position.ownerRole`, `EvalStep`, `IsTerminal`, `EvalGame`, `Run`, `PlayerWinsRun`, `IsWinningStrategy` (`GameArena.lean`, `GameRuns.lean`) |
| Proposition 6 (`L511–525`, role invariance) | `reachable_role_eq_fixReachRole`, `prop_role_invariant`, `prop_role_invariant_of_isWellNamed` (`GameArena.lean`) |
| Theorem 7 (`L542–555`, positional determinacy) | `evalGame_determined`, `EvalGame.determined` (`GameSemantics.lean`) |
| Theorem 8 (`\label{thm::corectness-game-semantics}`, `L584–754`) | `p1HasWinningStrategy_iff_mem_gameTruthSet`, `p2HasWinningStrategy_iff_notMem_gameTruthSet`, `evalGame_correct_of_fallible_eq_empty`, `evalGame_correct_mdp_of_fallible_eq_empty`, `evalGame_correct_is5`, `exampleIS5Model_evalGame_fixpoint_witness` (`GameSemantics.lean`; fallible separation in `exampleFallibleCKModel_game_vs_truthSet_and_truthSetMdP`) |
| Proposition 9 (`L768–771`, classical $\mathsf{S5}$ invariance) | `IS5Model.ofClassicalS5`, `IS5Model.classicalS5_modOp_equiv_iff`, and general `IS5Model.truthSet_modOp_equiv_iff` (`Models.lean`) |
| Lemma 10 (`\label{lem::glue_lemma-intuitionistic}`, `L773–806`) | `IS5Model.truthSet_modOp_mono_compRel`, `IS5Model.truthSet_modOp_equiv_iff`, `IS5Model.truthSet_modOp_isSaturated` (`Models.lean`) |
| Lemma 11 (`\label{lem::intuitionistic-eta_x-varphi_equiv_varphi2}`, `L812–819`) | Unrestricted claim disproved (`disproof_twoStep_*`, `disproof_unbounded_posModal` in `CollapseDisproofs.lean`); repaired on sharp conditions (`is5_nu_twoStep_collapse`, `is5_mu_twoStep_collapse` in `CollapseRepaired.lean`) |
| Theorem 12 (`\label{thm::the_collapse}`, `L871–874`) | Unrestricted claim disproved (`not_isModal_collapse_is5`, `not_isModal_collapse_is5_posModal` in `CollapseDisproofs.lean`); repaired on `Formula.IsCollapsible` (`is5_collapsible_to_isModal`, `is5_collapsible_to_isModal_of_isClosed` in `CollapseRepaired.lean`) |
| Lemma 14 (`\label{lem::soundness}`, `L908–927`) | `MuIS5Provable.sound`, `MuIS5Provable.sound_closed` (`MuIS5.lean`) |
| Lemma 15 (`\label{lem::provable_monotonicity}`, `L933–970`) | `provable_monotonicity`, `provable_monotonicity_pos`, `provable_monotonicity_neg` (`MuIS5.lean`) |
| Lemma 16 (`\label{lem::provable_collapse}`, `L974–977`) | Unrestricted claim disproved (`disproof_muIS5TwoStep_*` in `MuIS5.lean`); repaired on sharp conditions (`muIS5_nu_twoStep_collapse`, `muIS5_mu_twoStep_collapse` in `MuIS5.lean`) |
| Theorem 17 (`\label{thm::the_provable-collapse_for_CS5}`, `L992–996`) | Unrestricted claim disproved (`disproof_muIS5Collapse_phiNegImp`, `disproof_muIS5Collapse_phiPosMu` in `MuIS5.lean`); repaired on `Formula.IsCollapsible` (`MuIS5Provable.collapsible_biimp_of_uniqueBinders`, `MuIS5Provable.collapsible_biimp_of_isClosed` in `MuIS5.lean`) |
| Lemma 18 (`\label{lem::equiv_is_equiv}`, `L1015–1044`) | Unconditional equivalence on $M_c$: `IsMuIS5Theory`, `CanonicalMuIS5World`, `canonicalMuIS5Rel_isEquivRel` (`MuIS5Canonical.lean`; modal analog `canonicalIS5Rel_isEquivRel` in `IS5Completeness.lean`) |
| Lemma 19 (`\label{lem::equiv_is_confluent}`, `L1046–1085`) | Unconditional backward confluence on $M_c$: `exists_canonicalMuIS5_world_le_and_rel`, `canonicalMuIS5Rel_isBackwardConfluent` (`MuIS5Canonical.lean`; modal analog in `IS5Completeness.lean`) |
| Lemma 20 (`\label{lem::mc-is-canonical}`, `L1088–1098`) | Unconditional verification that $M_c$ is an `IS5Model`: `canonicalMuIS5Model` (`MuIS5Canonical.lean`) |
| Lemma 21 (`\label{lem::truth-lemma}`, `L1102–1214`) | `canonicalMuIS5Model_truthSet_modal_iff` (all modal formulas on $M_c$), `canonicalMuIS5Model_truthSet_collapsible_iff` (closed collapsible $\mu$-formulas on $M_c$, `MuIS5Canonical.lean`), and `canonicalIS5Model_truthSet_iff` (`IS5Completeness.lean`) |
| Theorem 13 (`\label{thm::completeness-muisf}`, `L897–900`, `L1216–1222`) | Repaired completeness for closed collapsible formulas via Zorn extension in $M_c$: `muIS5_completeness_collapsible`, `muIS5Provable_iff_is5Provable_collapseToModal` (`MuIS5Canonical.lean`) |

## Formalization Conventions & Proof Notes

Alongside the statement discrepancies and countermodels recorded in `## Formalization Notes`, the formalization resolves several routine presentation and proof-detail points in `mu-game-semantics.tex`:

- **Polarity and well-boundedness (`L158–169`, `L183`)**: `OccursPos` and `OccursNeg` supply the omitted clauses for $\top$ and for $\eta Y.\varphi$ when $Y \neq X$. `Formula.IsWellNamed` uses binder uniqueness (`Formula.UniqueBinders`, sufficient for game semantics and role invariance) while separating out the literal single-occurrence bound condition (`Formula.HasSingleBoundOcc`).
- **Minor semantic and tabular misprints**: `L210–211` (`\|\psi\|\cap\|\psi\|`, `\|\psi\|\cup\|\psi\|`), `L214` (quantifying over $v,w$ instead of $v,u$), `L311` (`v \preceq w' \equiv v'` for $v \preceq v'$ and $w' \equiv v'$), Table 1 `L462–463` (`v \preceq v` for $v \preceq u$, and omitted non-fallible $\bot/\top$ rows), `L500` prose swapping $\mu/\nu$ ownership relative to Table 1 (`L450–452`, `L473–475`, `L523`), `L968` (`\neg\psi` instead of $\psi \to \theta$), and `L1221` (citing Lemma 20 instead of Lemma 21) are formalized with their intended mathematical definitions.
- **Theorem 8 ordinal-signature indexing (`L607–754`)**: The source proof enumerates fixed points owned by the winning player $\mathsf{I}$ (respectively $\mathsf{II}$) in the augmented models $M_i^r$, whereas infinite regenerations contradict well-foundedness when ordinal approximants are assigned to the *opponent's* fixed points (`target.dual` in `envPrefix`, `GameSignatures.lean`). With opponent indexing, Theorem 8 holds in full on fallible-free models (`evalGame_correct_of_fallible_eq_empty`).
- **Lemma 19 primality check and Lemma 21 canonical $\Diamond$-step (`L1065–1077`, `L1176–1188`)**: In Lemma 19, the primality verification switches between $\Sigma$ and $\Phi$; `exists_canonicalMuIS5_world_le_and_rel` (and `exists_canonical_world_le_and_rel`) proves primality directly via `box_or_distrib` and `or_mem`. In the $\Diamond$-step of Lemma 21, `muIS5_truthLemma_dia_witness` (and `truthLemma_dia_witness`) corrects typographical slips (`\Upsilon^\Box \subseteq \Sigma`, `\chi \in \Upsilon^\Box`) and verifies consistency ($N$), primality ($DP$), and $\Sigma \subseteq \Delta^\Diamond$ in the Zorn extension.
