# Internal and External Calculi: Ordering the Jungle without Being Lost in Translations

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the English-language paper *"Internal and External Calculi: Ordering the Jungle without Being Lost in Translations"* (`arXiv:2312.03426v2`, published DOI `10.18778/0138-0680.2025.02`). All declarations across all 23 leaf modules reside inside `namespace Papers.arxiv_2312_03426` and are verified with zero `sorry`s under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero external megatheorem axioms.

Two localized calculus-rule and formula-interpretation discrepancies in compiled `main_BSL.tex` (`arXiv:2312.03426v2`, Items 4–5) are formally shown not to hold as printed via counterexample under standard Lean axioms and repaired so that every downstream theorem and proof translation goes through in full, while three additional items (Items 1–3) document earlier preprint typos already corrected in `arXiv:2312.03426v2`; see [Formalization Notes](#formalization-notes) for details and additional source disclosures.

## Formalization Notes

Formalization notes for Tim S. Lyon, Agata Ciabattoni, Didier Galmiche, Marianna Girlando, Dominique Larchey-Wendling, Daniel Méry, Nicola Olivetti, and Revantha Ramanayake, *"Internal and External Calculi: Ordering the Jungle without Being Lost in Translations"*, `arXiv:2312.03426v2` (published DOI `10.18778/0138-0680.2025.02`). Items 4–5 below correspond to verified discrepancies in the compiled source `main_BSL.tex` (with all standing and local hypotheses intact), whereas Items 1–3 document typos from earlier preprint drafts that are already corrected in `main_BSL.tex` (`arXiv:2312.03426v2`). Each item is accompanied by compiling formal counterexamples/disproofs under standard Lean axioms inside `namespace Papers.arxiv_2312_03426` and an adjusted or standard formulation that preserves every downstream theorem in the paper. Additional formalization disclosures (source BNF typo, commented-out TeX blocks formalized in full, and omitted `GBI` side condition) follow Item 5.

---

### 1. Modal Transitivity Correspondence Axiom (Earlier Preprint Draft)

- **Source location**: Section 1.1, Figure 1 (`fig:correspondences`, `main_BSL.tex:280`) in `arXiv:2312.03426v2`.
- **Note**: In compiled `main_BSL.tex`, the Transitivity row already prints the corrected modal axiom $\Box A \to \Box \Box A$ (axiom $4$). In an earlier preprint draft, the Transitivity row listed the frame condition $\forall w, v, u\,(wRv \land vRu \to wRu)$ paired with $\Box \Box A \to \Box A$ (which corresponds to density, $\forall w, u\,(wRu \to \exists v\,(wRv \land vRu))$) rather than $\Box A \to \Box \Box A$. Both directions of that earlier correspondence fail:
  - Transitive frames need not validate $\Box \Box A \to \Box A$.
  - Frames validating $\Box \Box A \to \Box A$ for every modal formula $A \in \mathcal{L}_M$ need not be transitive (for example, any reflexive non-transitive frame validates $\Box\Box A \to \Box A$).
- **Lean counterexamples** (`Papers/arxiv_2312_03426/ModalS5Semantics.lean`):
  - `Papers.arxiv_2312_03426.exists_trans_frame_not_validOnFrame_boxBox_imp_box` constructs the nonempty transitive frame $(\mathrm{Fin}\,2, \{(0, 1)\})$ and proves it refutes $(\text{atom } p).\text{box}.\text{box}.\text{imp} (\text{atom } p).\text{box}$ at world $0$.
  - `Papers.arxiv_2312_03426.exists_not_trans_frame_validOnFrame_boxBox_imp_box` constructs the reflexive 3-world chain on $\mathrm{Fin}\,3$ ($\{(x, y) \mid x = y \lor (x = 0 \land y = 1) \lor (x = 1 \land y = 2)\}$) and proves it validates $\Box \Box A \to \Box A$ for all $A \in \mathcal{L}_M$ while failing transitivity at $(0, 1), (1, 2)$.
- **Formalization**: `Papers.arxiv_2312_03426.isTrans_iff_validOnFrame_axiomFour` establishes the standard frame correspondence between `SetRel.IsTrans R` and axiom $4$ ($\Box A \to \Box \Box A$).

---

### 2. Extraneous Relational Atom in $(\bot_l)$ in `L(IL)` (Earlier Preprint Draft)

- **Source location**: Section 3.4, `fig:labeled-calculus-Int` (`main_BSL.tex:2494-2497`) and Lemma 3 in `arXiv:2312.03426v2`.
- **Note**: In compiled `main_BSL.tex` (`arXiv:2312.03426v2`), $(\bot_l)$ already reads $\mathcal{R}, \Gamma, w : \bot \Rightarrow \Delta$ with no $w \leq u$ atom (`LILDerivH.botL` and `LILPrimeDeriv.botL` match `main_BSL.tex` verbatim). In an earlier draft variant, $(\bot_l)$ included an auxiliary relational atom $w \leq u$ in the antecedent ($\mathcal{R}, w \leq u, \Gamma, w : \bot \Rightarrow \Delta$). Under that variant, $\emptyset \Rightarrow w : \bot \supset p$ remains derivable in $\mathsf{L(IL)}$ by introducing $u \leq u$ via $(\mathsf{ref})$, but has no derivation in $\mathsf{L'(IL)}$ (where $(\mathsf{ref})$ and $(\mathsf{tra})$ are eliminated per Lemma 3): after applying $(\supset_r)$ bottom-up to obtain $w \leq u, u : \bot \Rightarrow u : p$, there is no relational atom $u \leq v$ with source $u$, and without $(\mathsf{ref})$ none can be introduced.
- **Lean counterexamples** (`Papers/arxiv_2312_03426/IntuitionisticLabeled.lean`):
  - `Papers.arxiv_2312_03426.DraftLILDeriv` and `Papers.arxiv_2312_03426.DraftLILPrimeDeriv` formalize $\mathsf{L(IL)}$ and $\mathsf{L'(IL)}$ with that earlier-draft $(\bot_l)$ rule containing $w \leq u$.
  - `Papers.arxiv_2312_03426.draftLILDeriv_bot_imp_var` proves $\emptyset \Rightarrow w : \bot \supset p$ is derivable in `DraftLILDeriv` via `ref`.
  - `Papers.arxiv_2312_03426.not_draftLILPrimeDeriv_bot_imp_var` proves `IsEmpty (DraftLILPrimeDeriv ⟨0, 0, {(w, IntFormula.bot.imp (.var p))}⟩)` by inductive invariant `BotImpInv`.
- **Formalization**: `Papers.arxiv_2312_03426.LILDerivH.botL` and `Papers.arxiv_2312_03426.LILPrimeDeriv.botL` follow compiled `main_BSL.tex` verbatim ($\mathcal{R}, \Gamma, w : \bot \Rightarrow \Delta$), yielding `lilPrimeDeriv_bot_imp_var`, Lemma 3 (`LILExtDeriv.toLILPrimeDeriv`, `LILDeriv.toLILPrimeDeriv`), and all downstream Section 3.4 translations (`IntuitionisticTranslation.lean`).

---

### 3. Inverted Rule Schemas in $G_{lV}$ (Earlier Preprint Draft)

- **Source location**: Section 3.5, `fig:labeled Calculus V` (`main_BSL.tex:2936-3005`) and Theorem 3.4 in `arXiv:2312.03426v2`.
- **Note**: In compiled `main_BSL.tex` (`arXiv:2312.03426v2`), `fig:labeled Calculus V` already prints $(\Vdash^{\exists}_l)$, $(\Vdash^{\exists}_r)$, and $(\preceq_r)$ in standard, non-inverted orientation (`GlVDeriv` matches `main_BSL.tex` verbatim). In an earlier draft variant, those three rules appeared with premise and conclusion inverted:
  - $(L\Vdash^{\exists})$ with premise $a \Vdash^{\exists} A, \Gamma \Rightarrow \Delta$ over conclusion $x \in a, x : A, \Gamma \Rightarrow \Delta$;
  - $(R\Vdash^{\exists})$ with premise $x \in a, \Gamma \Rightarrow \Delta, a \Vdash^{\exists} A$ over conclusion $x \in a, \Gamma \Rightarrow \Delta, x : A, a \Vdash^{\exists} A$;
  - $(R\preceq)$ with premise $\Gamma \Rightarrow \Delta, x : A \preceq B$ over conclusion $a \Vdash^{\exists} B, a \in S(x), \Gamma \Rightarrow \Delta, a \Vdash^{\exists} A$.
  Under those earlier inverted orientations, valid conditional sequents such as $\Rightarrow x : p \preceq p$ have no derivation, breaking completeness and the `IG(V)`-to-$G_{lV}$ translation theorem.
- **Lean counterexample** (`Papers/arxiv_2312_03426/ConditionalTranslation.lean`):
  - `Papers.arxiv_2312_03426.DraftGlVDeriv` encodes that earlier-draft inverted variant.
  - `Papers.arxiv_2312_03426.not_draftGlVDeriv_refl_pl` proves `IsEmpty (DraftGlVDeriv (GlVSeq.singleFormulaSeq x ((CondFormula.atom p).pl (.atom p))))`.
- **Formalization**: `Papers.arxiv_2312_03426.GlVDeriv` matches compiled `main_BSL.tex` (`fig:labeled Calculus V`) verbatim, yielding soundness (`GlVDeriv.sound`, `GlVDeriv.sound_formula`), `GlVDeriv.reflPlAtom`, admissibility of `(Mon∃)` (`GlVDeriv.monExists`), and the full `IG(V)`-to-$G_{lV}$ translation theorem (`translateIGVDeriv`, `translateIGVDeriv_formula`, `exampleCO_glV`).

---

### 4. Missing Absorbing Multiplicative Projection in `GBI` (`fig:gbi-structural-rules`) and Theorem 3.5

- **Source location**: Section 3.6, `fig:gbi-structural-rules` (`main_BSL.tex:3738-3739`) and Theorem 3.5 in `main_BSL.tex` (`arXiv:2312.03426v2`).
- **Note**: In `fig:gbi-structural-rules` ("Structural Rules of `GBI`"), the multiplicative projection rules $(P^i_{\mathfrak{m}})$ infer $\mathfrak{m}(\ell_1, \ell_2) \leqslant \ell, \Gamma \Rightarrow \Delta$ from $\ell_i \leqslant \ell, \mathfrak{m}(\ell_1, \ell_2) \leqslant \ell, \Gamma \Rightarrow \Delta$ under the side condition $\ell_{3-i} \in \{\mathrm{m}, \varpi\}$. This condition reflects $x \sqsubseteq x \otimes 1$ ($\ell_{3-i} = \mathrm{m}$) and $x \sqsubseteq x \otimes \infty$ ($\ell_{3-i} = \varpi$), while omitting the absorbing projection case $\ell_i = \varpi$ reflecting $\infty \sqsubseteq \infty \otimes y$ for arbitrary $y$ (Definition of Resource Monoid in Section 1.5). Without the absorbing case $\ell_i = \varpi$ (and without a cut rule in `GBI`), the `LBI`-provable sequent $\bot , q \Rightarrow p$ translates via `BTOL` (Section 3.6) to
  $$\mathfrak{m}(\ell_0, \ell_1) \leqslant \ell, \bot : \ell_0, q : \ell_1 \Rightarrow p : \ell,$$
  which is unprovable in printed `GBI` for distinct atoms $p \neq q$ (since $\ell_1 = \delta 1 \notin \{\mathrm{m}, \varpi\}$ prevents $(P^1_{\mathfrak{m}})$ from projecting $\ell_0 \leqslant \ell$ to apply $(K_l)$ / $(\bot_l)$).
- **Lean counterexamples** (`Papers/arxiv_2312_03426/BunchedGBI.lean` and `BunchedTranslation.lean`):
  - `Papers.arxiv_2312_03426.PrintedGBIDeriv` (`:= GBIDerivGen false`) formalizes the exact printed `GBI` rules without absorbing projection for $\ell_i = \varpi$.
  - `Papers.arxiv_2312_03426.PrintedGBIDeriv.sound_erratumCountermodel` proves that `PrintedGBIDeriv` is sound over a concrete 3-element algebra on `Fin 3 = {0 < 1 < 2}` (`0 = a`, `1 = m`, `2 = ϖ`, `⊕ = max`, `erratumMul` satisfying `0 ⊗ x = 0 = x ⊗ 0` and `x ⊗ y = max x y` otherwise — validating every resource-monoid axiom and $x \sqsubseteq x \otimes \infty$ while falsifying $\infty \sqsubseteq \infty \otimes 0$ since `2 ⊗ 0 = 0 < 2`).
  - `Papers.arxiv_2312_03426.not_printedGBIDeriv_bot_mComb` and `Papers.arxiv_2312_03426.not_printedGBIDeriv_btol_bot_mComb` prove that for distinct atoms $p \neq q$, neither the concrete sequent nor `btolSeq (.mComb (.form .aBot) (.form (.atom q))) (.atom p) δ` is derivable in `PrintedGBIDeriv`, contrasting with `lbiDerivBotMComb` in `LBI`.
- **Formalization**: `Papers.arxiv_2312_03426.GBIDeriv` (`:= GBIDerivGen true`) adds the two absorbing multiplicative projection constructors `projMAbs₁` ($\ell_1 = \varpi$) and `projMAbs₂` ($\ell_2 = \varpi$), preserving `dmKRS` soundness (`GBIDeriv.sound`), proving `gbiDerivBotMComb`, cut admissibility (`GBIDeriv.cut`), and the full `LBI`-to-`GBI` translation theorem (Theorem 3.5: `btol_deriv`, `lbiTheorem_to_gbiTheorem`).

---

### 5. Empty-Block Formula Interpretation $\iota$ in Section 3.5 (`IG(V)`)

- **Source location**: Section 3.5, formula interpretation $\iota$ (`main_BSL.tex:3020-3023`) and `CalcInt` (`main_BSL.tex:3064-3069`) in `arXiv:2312.03426v2`.
- **Note**: Section 3.5 defines the formula interpretation of a structured sequent as
  $$\iota(\Gamma \Rightarrow \Delta', [\Sigma_1 \triangleleft B_1], \ldots, [\Sigma_n \triangleleft B_n]) := \bigwedge \Gamma \to \bigvee \Delta' \lor \bigvee_{1 \le i \le n} \bigvee_{A \in \Sigma_i} (A \preceq B_i).$$
  When a block has an empty left multiset ($\Sigma_i = \emptyset$), the empty disjunction $\bigvee_{A \in \emptyset} (A \preceq B_i)$ evaluates to $\bot$, whereas the `(Jump)` rule of `IG(V)` derives $\Rightarrow [\emptyset \triangleleft p \land \neg p]$ from $p \land \neg p \Rightarrow \emptyset$. Under the single-sphere block semantics `CondBlock.SphereHoldsAt`, an empty block $[\emptyset \triangleleft B]$ asserts $\bot \preceq B$ (no sphere $\alpha \in S(w)$ realizes $B$), which coincides with `CondBlock.toFormula` on every block with $\Sigma_i \neq \emptyset$ (`CondBlock.sphereHoldsAt_iff_holdsAt`).
- **Lean counterexample** (`Papers/arxiv_2312_03426/ConditionalDefs.lean`):
  - `Papers.arxiv_2312_03426.IGVDeriv.emptyBlockCounterexampleSeq` defines $\Rightarrow [\emptyset \triangleleft p \land \neg p]$, and `Papers.arxiv_2312_03426.IGVDeriv.emptyBlockCounterexample` derives it in `IGVDeriv`.
  - `Papers.arxiv_2312_03426.IGVDeriv.not_isVValid_emptyBlockCounterexampleSeq` and `Papers.arxiv_2312_03426.IGVDeriv.not_isVValid_toFormula_emptyBlockCounterexampleSeq` prove that neither `IGSeq.IsVValid` nor `IGSeq.toFormula` is $\mathbf{V}$-valid on this derivable empty-block sequent.
- **Formalization**: `Papers.arxiv_2312_03426.IGVDeriv.sound_sphere` and `Papers.arxiv_2312_03426.IGVDeriv.sound_formula` prove unconditional soundness for `IGSeq.SphereIsVValid` and single-formula sequents, while `Papers.arxiv_2312_03426.IGVDeriv.sound` and `Papers.arxiv_2312_03426.IGVDeriv.sound_toFormula` make the nonempty-block hypothesis `∀ b ∈ S.blocks, b.lhs ≠ 0` explicit.

---

### Additional Source & Formalization Disclosures

- **Modal language $\mathcal{L}_M$ BNF typo (`main_BSL.tex:217`)**: The displayed grammar in `main_BSL.tex:217` prints `A \lor A` twice as a LaTeX typo where the second binary connective is conjunction `A \land A` (matching equation `(1)` at `main_BSL.tex:202` and the semantic clauses at `main_BSL.tex:248-250`). `S5Formula` (`ModalS5Semantics.lean`) includes `.atom`, `.bot`, `.or`, `.and`, `.imp`, and `.box` with derived negation `A.neg := A.imp .bot`, matching `main_BSL.tex:202, 242-259`, and all $\mathsf{S5}$ calculi (`L5Deriv`, `H5Deriv`, `SS5Deriv`, `HS5Deriv`) use `{id, botL, orL, orR, andL, andR, impL, impR}` per `fig:sequent-calculus-CL-log`, `fig:hyperseq-sfive`, and `fig:s5-hpyersequent-rules`.
- **Commented-out TeX blocks in compiled `arXiv:2312.03426v2`**: The simplified $\mathsf{S5}$ semantics (`SimplifiedSatisfies` / `SimplifiedValid`, `main_BSL.tex:296-312`), the worked axiom 5 derivation in $\mathsf{L(S5)}/\mathsf{H(S5)}$ (`main_BSL.tex:2233-2271`), Section 3.2 (`main_BSL.tex:2274-2361`, formalized in `ModalS5AnalyticCut.lean`), and the LaTeX figure inclusions `figureTrans3.pdf` / `der1cl` / `der2cl` (`main_BSL.tex:3246, 3291, 3322`) are inside TeX comments or `\begin{comment}...\end{comment}` blocks in compiled `arXiv:2312.03426v2` and are formalized alongside the active sections.
- **Omitted `(R)` and `(I_⊕)` occurrence side condition in `GBI` (`BunchedGBI.lean`)**: `fig:gbi-structural-rules` (`main_BSL.tex:3741-3744`) imposes the syntactic side condition that the label $\ell$ in `(R)` (`\ell \leqslant \ell`) and `(I_⊕)` (`\mathfrak{a}(\ell,\ell) \leqslant \ell`) must occur in $\Gamma, \Delta$ or $\{1, \top, \varpi\}$. Both `GBIDeriv` and `PrintedGBIDeriv` (`GBIDerivGen.refl`, `GBIDerivGen.idemA`) omit this occurrence side condition; this makes `GBIDeriv` slightly more permissive than the printed side conditions (used directly in `GBIDeriv.elim_bot` and `GBIDeriv.cut`) while remaining semantically sound in every `dmKRS` model and strictly strengthening the negative refutations `not_printedGBIDeriv_bot_mComb` and `not_printedGBIDeriv_btol_bot_mComb`.

## Source & Attribution

- **Title**: *Internal and External Calculi: Ordering the Jungle without Being Lost in Translations*
- **Author(s)**: Tim S. Lyon, Agata Ciabattoni, Didier Galmiche, Marianna Girlando, Dominique Larchey-Wendling, Daniel Méry, Nicola Olivetti, Revantha Ramanayake
- **Copyright**: Copyright © 2023 Tim S. Lyon, Agata Ciabattoni, Didier Galmiche, Marianna Girlando, Dominique Larchey-Wendling, Daniel Méry, Nicola Olivetti, Revantha Ramanayake (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2312.03426 (`arXiv:2312.03426v2`); DOI: https://doi.org/10.18778/0138-0680.2025.02; arXiv cs.LO
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Canonical Upstream Reuse

- **Shared carriers**: Builds directly on `PaperLib.Logic.Modal.Correspondence` (`ModalFormula`, `SetRel.IsRefl`/`IsSymm`/`IsTrans`/`IsEuclidean`, frame correspondence), `PaperLib.Logic.Intuitionistic.Kripke` (`IntFormula`, `IntFormula.Forces`, `ValidInKripke`, `KripkeEntails`), and `Mathlib.Combinatorics.SimpleGraph.Acyclic` (`SimpleGraph.IsTree`, `SimpleGraph.IsAcyclic`, `SimpleGraph.Connected`).
- **Complete formal coverage**: Formalizes every mathematical definition, logic, calculus, soundness theorem, structural-rule admissibility theorem, cut-elimination theorem, correspondence/equivalence theorem, inter-calculus translation theorem, worked derivation example, and negative counterexample across Sections 1–4 of `main_BSL.tex` (plus the commented-out alternative $\mathsf{S5}$ semantics, §3.1 example, and §3.2 analytic-cut translation). Expository background prose without formal lemmas or theorems—specifically the introductory classical sequent notation (`S(CP)`) in Section 2.1, the brief notational illustrations of Masini's 2-sequents and Lellmann's linear nested sequents in Section 2.3, and the informal conceptual discussion of "internal" versus "external" terminology in Section 4.2—is survey prose rather than formal claims, whereas Section 2.1's `S(IL)` (`IntNUOVO`) and Section 4.1's formal sequent-to-formula translations $\tau$ (`s5SeqFormula`, `hyperSeqFormula`, `nilFormula`) are formalized in full.

## Repaired Formalization Notes

Two localized figure/statement discrepancies in compiled `main_BSL.tex` (Items 4–5 below, alongside three earlier-draft typos already corrected in `arXiv:2312.03426v2` in Items 1–3) were verified with explicit Lean counterexamples and repaired/clarified; full statements, disclosures, and witnesses are documented in [Formalization Notes](#formalization-notes):

1. **Modal transitivity correspondence (earlier draft of Figure 1, Section 1.1)**: Already corrected to $\Box A \to \Box\Box A$ in compiled `main_BSL.tex`; an earlier draft printed $\Box\Box A \to \Box A$ (density). Countermodels `exists_trans_frame_not_validOnFrame_boxBox_imp_box` and `exists_not_trans_frame_validOnFrame_boxBox_imp_box`; correspondence in `main_BSL.tex` is `isTrans_iff_validOnFrame_axiomFour`.
2. **Intuitionistic labeled $(\bot_l)$ (earlier draft of `L(IL)`, Section 3.4)**: Already corrected to $\mathcal{R}, \Gamma, w : \bot \Rightarrow \Delta$ in compiled `main_BSL.tex` (`LILDerivH.botL`, `LILPrimeDeriv.botL`); an earlier draft included an extraneous $w \leq u$ atom making $\bot \supset p$ unprovable in `DraftLILPrimeDeriv` (`not_draftLILPrimeDeriv_bot_imp_var`).
3. **Conditional logic $G_{lV}$ rule orientations (earlier draft of `fig:labeled Calculus V`, Section 3.5)**: Already printed in standard orientation in compiled `main_BSL.tex` (`GlVDeriv`); an earlier draft inverted $(L\Vdash^{\exists})$, $(R\Vdash^{\exists})$, and $(R\preceq)$, making $\Rightarrow x : p \preceq p$ unprovable in `DraftGlVDeriv` (`not_draftGlVDeriv_refl_pl`).
4. **Bunched logic `GBI` absorbing multiplicative projection (`fig:gbi-structural-rules` and Theorem 3.5, Section 3.6)**: $(P^i_{\mathfrak{m}})$ side condition $\ell_{3-i} \in \{\mathrm{m}, \varpi\}$ omits absorbing projection $\infty \sqsubseteq \infty \otimes w$ ($\ell_i = \varpi$). A concrete `Fin 3` countermodel (`PrintedGBIDeriv.sound_erratumCountermodel`) proves `not_printedGBIDeriv_bot_mComb` and `not_printedGBIDeriv_btol_bot_mComb`, while repaired `GBIDeriv` (`projMAbs₁`/`projMAbs₂`) proves `gbiDerivBotMComb`, `GBIDeriv.cut`, and `btol_deriv`.
5. **Conditional logic `IG(V)` empty-block formula interpretation $\iota$ (Section 3.5)**: Under $\iota$, empty blocks $[\emptyset \triangleleft B]$ yield $\bigvee_{A \in \emptyset}(A \preceq B) = \bot$ rather than $\bot \preceq B$, falsifying `IGSeq.toFormula` on `emptyBlockCounterexampleSeq p` (`not_isVValid_emptyBlockCounterexampleSeq`). Unconditional soundness holds for `IGVDeriv.sound_sphere` and `IGVDeriv.sound_formula`; `IGVDeriv.sound` and `IGVDeriv.sound_toFormula` carry `∀ b ∈ S.blocks, b.lhs ≠ 0`.

## Module Inventory

### 1. Modal Logic $\mathsf{S5}$ (§1.1, §2.2, §3.1, §4.1, and commented-out §3.2)
- [`ModalS5Semantics.lean`](Papers/arxiv_2312_03426/ModalS5Semantics.lean): Modal language $\mathcal{L}_M$ (`S5Formula` over `{atom, bot, or, and, imp, box}`), Kripke and commented-out simplified $\mathsf{S5}$ semantics (`S5Formula.isS5Valid_iff_simplifiedValid`), frame correspondences (`T`, `B`, `4`, `5`), and earlier-draft transitivity counterexamples.
- [`ModalS5LabeledHyper.lean`](Papers/arxiv_2312_03426/ModalS5LabeledHyper.lean): Labeled $\mathsf{L(S5)}$ (`L5Deriv`) and hypersequent $\mathsf{H(S5)}$ (`H5Deriv`), height- and skeleton-preserving derivation isomorphism (Proposition 1: `L5Deriv.toH5Deriv`, `H5Deriv.toL5Deriv`, `H5Deriv.toH5Deriv_toL5Deriv`), soundness, commented-out axiom `5` example, and Section 4.1 `s5SeqFormula`/`hyperSeqFormula` equivalences.
- [`ModalS5AnalyticCut.lean`](Papers/arxiv_2312_03426/ModalS5AnalyticCut.lean): Sequent calculus $\mathsf{S(S5)}$ with restricted cuts (`SS5Deriv`, `SS5AnalyticDeriv`), cut-free $\mathsf{H(S5')}$ (`HS5Deriv`), multiset $(s5')$ derivation, and analytic-cut translation (`HS5Deriv.toSS5AnalyticDeriv`) from commented-out §3.2.

### 2. Display Calculi & Belnap's Cut-Elimination (§2.6)
- [`DisplayDefs.lean`](Papers/arxiv_2312_03426/DisplayDefs.lean): Display structures and sequents (`DisplayStruct`, `DisplaySeq`), one-hole contexts and polarity, display property (`standardDisplayStep_hasDisplayProperty`), schematic calculi (`DisplayCalculus`), and Belnap's conditions `(C1)`–`(C8)` (`BelnapConditions`).
- [`DisplayCutElim.lean`](Papers/arxiv_2312_03426/DisplayCutElim.lean): Parametric cut lemmas (`left_parametric_cut`, `right_parametric_cut`), cut admissibility (`cut_admissible`), and Belnap's general cut-elimination theorem (`general_cut_elimination`, Section 2.6).
- [`DisplayTenseInst.lean`](Papers/arxiv_2312_03426/DisplayTenseInst.lean): Wansing's two-sided display calculus $\mathsf{D2(Kt)}$ (`tenseDisplayCalculus`), verification of `(C1)`–`(C8)` (`tenseDisplayCalculus_belnapConditions`), cut-elimination corollary (`tenseDisplayCalculus_cut_elimination`), and example derivation.

### 3. Tense Logic $\mathsf{Kt}$ (§1.2, §2.5–§2.7, §3.3)
- [`TenseKtDefs.lean`](Papers/arxiv_2312_03426/TenseKtDefs.lean): Tense language $\mathcal{L}_T$ (`KtFormula`), Kripke semantics, unordered nested sequents (`KtNestedSeq` quotient), calculus `N(Kt)` (`NKtDeriv`), soundness, and axiom `K` example.
- [`TenseKtCalculi.lean`](Papers/arxiv_2312_03426/TenseKtCalculi.lean): One-sided display calculus `D(Kt)` (`DKtDeriv`), display equivalence (`KtDisplayEquiv`), labeled calculus `L(Kt)` (`LKtSeq`, `LKtDeriv`), and soundness of both calculi.
- [`TenseKtTranslation.lean`](Papers/arxiv_2312_03426/TenseKtTranslation.lean): Labeled polytree sequents (`LKtSeq.IsPolytree`), polytree preservation (Lemma 1: `LKtDeriv.isPolytreeDeriv_formula`), translation `ldkt` (Section 3.3) with three-world worked example, re-rooting invariance (Lemma 2: `ldkt_displayEquiv`), and step-wise translation `L(Kt)` $\to$ `D(Kt)` (Theorem 3.1: `LKtDeriv.lab_to_dis_kt`).

### 4. Intuitionistic Logic $\mathsf{IL}$ (§1.3, §2.1, §2.5, §2.7, §3.4, §4.1)
- [`IntuitionisticDefs.lean`](Papers/arxiv_2312_03426/IntuitionisticDefs.lean): Bridge to `PaperLib.Logic.Intuitionistic.Kripke`, multi-succedent `S(IL)` (`SILDeriv`) with soundness and cut admissibility (`SILDeriv.cut`), nested calculus `N(IL)` (`NILDeriv`) with soundness and example, and Section 4.1 translation `nilFormula` (`forces_nilFormula_iff`).
- [`IntuitionisticLabeled.lean`](Papers/arxiv_2312_03426/IntuitionisticLabeled.lean): Labeled `L(IL)` (`LILDeriv`) with soundness, admissibility of `lsub`, weakening, contraction, and `lift`, translation `S(IL)` $\to$ `L(IL)` (Theorem 3.2: `SILDeriv.toLILDeriv`), refined `L'(IL)` (`LILPrimeDeriv`), Lemma 3 (`LILDeriv.toLILPrimeDeriv`), and earlier-draft $(\bot_l)$ counterexample (`not_draftLILPrimeDeriv_bot_imp_var`).
- [`IntuitionisticTranslation.lean`](Papers/arxiv_2312_03426/IntuitionisticTranslation.lean): Labeled trees (`IsLabeledTree`), treelike derivation theorem (Lemma 4: `lem_refined_labeled_int_is_treelike`), translation `lnint` (Section 3.4) with worked example, `L(IL)` $\to$ `N(IL)` (Lemma 5: `lem_lab_to_nest_int`), `N(IL)` $\to$ `S(IL)` (Lemma 6: `lem_nest_to_seq_int`), and `L(IL)` $\to$ `S(IL)` (Theorem 3.3: `thm_lab_to_seq_int`).

### 5. Conditional Logic $\mathbf{V}$ (§1.4, §3.5)
- [`ConditionalDefs.lean`](Papers/arxiv_2312_03426/ConditionalDefs.lean): Conditional language (`CondFormula` over `{atom, bot, or, and, imp, pl}`), Lewis sphere models (`SphereModel`), validity of `(TR)`, `(CO)`, `(CPA)` and `(CPR)`, structured sequents (`IGSeq`) and formula interpretation $\iota$ (`IGSeq.toFormula`), calculus `IG(V)` (`IGVDeriv`), soundness, empty-block counterexample (`emptyBlockCounterexample`), and worked example (`IGVDeriv.exampleCO`).
- [`ConditionalTranslation.lean`](Papers/arxiv_2312_03426/ConditionalTranslation.lean): Labeled calculus $G_{lV}$ (`GlVDeriv`), soundness, earlier-draft inverted-rule counterexample (`not_draftGlVDeriv_refl_pl`), admissibility of label substitution, weakening, contraction, and `(Mon∃)` (`GlVDeriv.monExists`), forward translation `IG(V)` $\to$ $G_{lV}$ (Theorem 3.4: `translateIGVDeriv`, `exampleCO_glV`), and reverse block reassembly (`reassembleIGSeq`, `reassembleIGSeq_translateIGSeq`, `reassembleIGSeq_sound`).

### 6. Bunched Implications Logic $\mathsf{BI}$ (§1.5, §2.4, §3.6)
- [`BunchedDefs.lean`](Papers/arxiv_2312_03426/BunchedDefs.lean): Resource monoids (`ResourceMonoid`), `dmKRS` and `smKRS` semantics with equivalence (`BIFormula.dmForces_iff_smForces`), bunches (`Bunch`, `BunchEquiv`), `LBI` (`LBIDeriv`), soundness, and worked proof `lbiExampleDeriv`.
- [`BunchedGBI.lean`](Papers/arxiv_2312_03426/BunchedGBI.lean): Label algebra (`BILabel`), labeled `GBI` family (`GBIDerivGen`, repaired `GBIDeriv`, printed `PrintedGBIDeriv`), `dmKRS` soundness, `fig:gbi-structural-rules` `Fin 3` countermodel (`PrintedGBIDeriv.sound_erratumCountermodel`, `not_printedGBIDeriv_bot_mComb`), label substitution (`GBIDeriv.subst_exists`), and worked `GBI` proof (`gbiExampleDeriv`).
- [`BunchedWeakening.lean`](Papers/arxiv_2312_03426/BunchedWeakening.lean): Height-preserving combined weakening (`GBIDeriv.wk_height`), admissible transitivity, and absorbing-bottom elimination (`GBIDeriv.elim_bot`) for repaired `GBI`.
- [`BunchedCutRight.lean`](Papers/arxiv_2312_03426/BunchedCutRight.lean): Base-case and principal-cut multicut reductions and right-derivation inversion (`BunchedCutAux.multicut_right`).
- [`BunchedCutElim.lean`](Papers/arxiv_2312_03426/BunchedCutElim.lean): Multi-label monotone multicut (`GBIDeriv.multicut`) and single-formula cut admissibility (`GBIDeriv.cut`) in repaired `GBI`.
- [`BunchedLTOB.lean`](Papers/arxiv_2312_03426/BunchedLTOB.lean): Reverse translation `LTOBRel` / `LTOBSeqRel` (Section 3.6), worked example (Section 3.6), and failure witnesses for root ambiguity, non-uniqueness, self-loops, and resource-order contravariance (`Fin 5` `contravarianceResourceMonoid`).
- [`BunchedBTOLDefs.lean`](Papers/arxiv_2312_03426/BunchedBTOLDefs.lean): Tree-addressed `PathLabel`, subtree substitutions, `btolBunch` / `btolSeq` (Section 3.6) with worked examples, context decomposition (`btolBunch_plug`), and absorbing falsity propagation (`btolCtx_bot`).
- [`BunchedBTOLEquiv.lean`](Papers/arxiv_2312_03426/BunchedBTOLEquiv.lean): `HoleCtx` invariant and invariance of repaired `GBI` provability under `BunchEquiv` (`btol_equiv_iff`).
- [`BunchedTranslation.lean`](Papers/arxiv_2312_03426/BunchedTranslation.lean): Full `LBI` $\to$ `GBI` translation theorem (Theorem 3.5: `btol_deriv`, `lbiTheorem_to_gbiTheorem`), `BTOL` contrast against `PrintedGBIDeriv` (`not_printedGBIDeriv_btol_bot_mComb`), and exact round-trip characterization of `LTOBRel` on `BTOL` images (`ltobRel_btolSeq_iff`, `ltobSeqRel_btolSeq_iff`).

## Verification

All checks run scoped to the paper package under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2312_03426.BunchedTranslation
lake exe axioms --module Papers.arxiv_2312_03426.BunchedTranslation
```
