# Kolmogorov's Last Discovery? (Kolmogorov and Algorithmic Statistics)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, intermediate propositions, and main theorems
in **arXiv:2303.13185v2**.

## Source & Attribution

- **Title**: *Kolmogorov's Last Discovery? (Kolmogorov and algorithmic statistics)* (listed on arXiv
  metadata as *Kolmogorov Last Discovery? (Kolmogorov and Algorithmic Statictics)*)
- **Authors**: Alexey Semenov, Alexander Shen, and Nikolay Vereshchagin
- **Copyright**: Copyright © 2023 Alexey Semenov, Alexander Shen, Nikolay Vereshchagin (retained
  under CC BY 4.0)
- **Source**: https://arxiv.org/abs/2303.13185 (`arXiv:2303.13185v2`, submitted March 23, 2023; arXiv
  metadata also lists an updated date of October 17, 2023, and this formalization pins the staged
  `v1` source under `arXiv:2303.13185`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) —
  https://creativecommons.org/licenses/by/4.0/ (full legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original work is provided "as-is" without warranties or
  conditions of any kind, as set forth in Section 5 (Disclaimer of Warranties and Limitation of
  Liability) of CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules under `Papers/arxiv_2303_13185/` and
  the companion `README.md` file constitute an AI-generated formalization adapted from
  `arXiv:2303.13185v2`, translating the paper's mathematical definitions, propositions, and
  theorems into machine-checked Lean 4 proofs. No endorsement by or affiliation with the original
  authors or copyright holders is implied.

## Mathematical Scope

- Throughout `arXiv:2303.13185v2` (following Kolmogorov's 1965 convention noted in Section 1),
  $K(x)$ denotes **plain** Kolmogorov complexity (`Computability.plainComplexity` on the normalized
  optimal universal plain machine `Computability.univPlainMachine`); prefix-free comparisons via
  `Computability.prefixComplexity` are also provided where relevant.
- Every formalizable mathematical statement in the compiled source
  (`kolmogorov-algorithmic-statistics.tex`) — including the
  Kolmogorov–Levin chain rule and symmetry of algorithmic mutual information (proved in
  `PaperLib.Computability.KolmogorovComplexity.Symmetry`), the computable arbitrarily slow
  decompression theorem of Section 1, Gács's busy-beaver equivalence and Blum-measure invariance,
  two-part descriptions, the binary Shannon entropy coding bound, Kolmogorov's structure function,
  minimal sufficient statistics, Koppel's sophistication, dyadic conversion of finitely supported
  rational probability distributions to uniform finite-set models, $\Delta$-randomness, Shen's
  existence of non-stochastic strings, selection-rule frequency stability, the Gács–Tromp–Vitányi
  two-element separation, the Vereshchagin–Vitányi (2004) model selection theorem, the
  resource-bounded vs. structure-function equivalence (Antunes–Bauwens–Souto–Teixeira 2017), and
  the boxed **Main Theorem of Algorithmic Statistics** — is proved from first principles on partial
  recursive machines.
- Biographical narrative, historical commentary on unpublished talk transcripts, quoted external
  abstracts/literature remarks (e.g., one-way functions vs. polynomial-time symmetry of information
  in Section 1, Mises–Church 1967, Asarin 1987, and infinite-sequence recursion theory), and
  uncompiled text after `\end{document}` are historical context outside formalization scope.

## Formalization Notes

1. **Domain restriction in Section 4 (`k ↦ k + H_k(x) - K(x)` vs. `min_{K(S) ≤ k} δ(x | S)`)**:
   - **Compiled source location**: `arXiv:2303.13185v2`, Section 4
     (`kolmogorov-algorithmic-statistics.tex`, lines 591–612).
   - **Divergence & mathematical analysis**: The second curve bullet displays
     $k \mapsto k + H_k(x) - K(x)$ (`Papers.arxiv_2303_13185.rawStructureCurve`) and immediately
     restates it as $\min_{K(S) \le k} \delta(x \mid S)$ (`Papers.arxiv_2303_13185.optCurve`),
     followed by the boxed Main Theorem asserting pairwise $O(\log n)$-neighborhood equivalence of
     the three upper-graphs without explicitly stating the domain restriction $k \le K(x)$ on the
     first formula. Since every finite set $S \ni x$ has $|S| \ge 1$, $H_k(x) \ge 0$ everywhere, so
     $k + H_k(x) - K(x) \ge k - K(x)$ grows linearly for $k > K(x)$, whereas
     $\min_{K(S) \le k} \delta(x \mid S)$ stabilizes at $O(1)$ for $k \ge K(\{x\})$. On strings of
     low complexity such as $x = 0^n$ (`natAsString n`), the point $(n, 0)$ lies in the
     upper-graphs of the resource-bounded and stochasticity curves while remaining at $\ell_\infty$
     distance $\ge (n - O(\log n)) / 2$ from the upper-graph of `rawStructureCurve`.
   - **Formalized results (`Papers/arxiv_2303_13185/Equivalence.lean`)**:
     - Unrestricted refutation on $0^n$ under standard Lean axioms:
       `Papers.arxiv_2303_13185.exists_natAsString_rawStructureCurve_linear_gap`,
       `Papers.arxiv_2303_13185.not_global_stochCurve_rawStructureCurve_equiv`,
       `Papers.arxiv_2303_13185.not_global_resourceCurve_rawStructureCurve_equiv`, and
       `Papers.arxiv_2303_13185.not_global_optCurve_rawStructureCurve_equiv`.
     - Global Main Theorem using the optimality-deficiency curve `optCurve`:
       `Papers.arxiv_2303_13185.main_theorem_algorithmic_statistics`.
     - Sharp restricted-domain equivalence between `optCurve` and `rawStructureCurve` on
       $k \le C(x)$ (`restrictedUpperGraph`):
       `Papers.arxiv_2303_13185.exists_restrictedUpperGraph_optCurve_rawStructureCurve_equiv`.
2. **Endnote 13 coordinate shift (`(m - s, s)` vs. `(m - s, m - C(x))`)**:
   - **Compiled source location**: `arXiv:2303.13185v2`, Endnote 13
     (`kolmogorov-algorithmic-statistics.tex`, lines 611–612).
   - **Divergence & mathematical analysis**: Endnote 13 describes the Gács–Tromp–Vitányi
     sublevel enumeration curve by marking $(m - s, s)$ ("complexity $m - s$ and size $s$"),
     which gives structure-function coordinates $(k, H_k(x))$ rather than optimality-deficiency
     coordinates $(k, k + H_k(x) - K(x)) = (m - s, m - K(x))$. On incompressible $n$-bit strings
     ($K(x) \ge n$), the point $(K(\{0,1\}^n), K(\{0,1\}^n))$ lies in `upperGraph (optCurve x)`
     with both coordinates $O(\log n)$, whereas every point $(q_1, q_2)$ in the literal
     $(m - s, s)$ upper-graph satisfies $q_1 + q_2 \ge m \ge n$, giving an $\Omega(n)$ separation.
   - **Formalized results (`Papers/arxiv_2303_13185/Curves.lean`)**:
     - Literal $(m - s, s)$ upper-graph and incompressible-string refutation against `optCurve`
       (`Papers/arxiv_2303_13185/Curves.lean`):
       `Papers.arxiv_2303_13185.literalEnumUpperGraph`,
       `Papers.arxiv_2303_13185.exists_incompressible_literalEnumUpperGraph_linear_gap`, and
       `Papers.arxiv_2303_13185.not_global_optCurve_literalEnumUpperGraph_equiv`.
     - Optimality-deficiency shifted curve $(m - s, m - C(x))$ and $O(\log n)$-neighborhood
       equivalence with `optCurve`: `Papers.arxiv_2303_13185.enumUpperGraph` and
       `Papers.arxiv_2303_13185.exists_enumUpperGraph_optCurve_equiv`.
3. **Blum-measure invariance shift in Section 1 ($O(1)$ vs. $O(\log n)$ in $k$)**:
   - **Compiled source location**: `arXiv:2303.13185v2`, Section 1
     (`kolmogorov-algorithmic-statistics.tex`, lines 200–206).
   - **Divergence & mathematical analysis**: Section 1 states that resource-bounded complexity at
     budget $B(k)$ becomes machine-independent up to arbitrary computable transformations of
     resources and an $O(1)$ shift in $k$. For any computable transformation $f : \mathbb{N} \to \mathbb{N}$
     of the resource/cost bound alone, an $O(1)$ shift in $k$ holds
     (`Papers.arxiv_2303_13185.exists_plainComplexityBounded_busyBeaver_le_computable`,
     `Papers.arxiv_2303_13185.exists_blumPlainComplexity_busyBeaver_le_map`), as does the $O(1)$
     shift between $B(k)$ and halting-time busy beaver `busyBeaverTime`
     (`Papers.arxiv_2303_13185.exists_busyBeaver_equiv_busyBeaverTime`). For two arbitrary abstract
     Blum complexity measures $\Phi_1, \Phi_2$ (`PaperLib.Computability.IsBlumMeasure`), however,
     Blum's recursive relatedness theorem yields a bound $R(i, s)$ depending on the input code
     $i = \mathrm{encode}(p, [])$ of size controlled by $n = |x|$ (via the print program). An
     $O(1)$ shift in $k$ fails for general Blum measures (at $k = 0$, $\Phi_1$ can assign cost $0$
     to print programs while $\Phi_2(c, i) = \mathrm{step}(c, i) + i$ exceeds $B(c)$ on all
     strings outside finitely many outputs), whereas an $O(\log n)$ shift in $k$ holds uniformly.
   - **Formalized results (`Papers/arxiv_2303_13185/BusyBeaverBlum.lean`)**:
     - $O(1)$-shift invariance for computable cost transformations:
       `Papers.arxiv_2303_13185.exists_plainComplexityBounded_busyBeaver_le_computable` and
       `Papers.arxiv_2303_13185.exists_blumPlainComplexity_busyBeaver_le_map`.
     - Refutation of $O(1)$-shift invariance for general abstract Blum measures under standard Lean
       axioms: `Papers.arxiv_2303_13185.exists_blumMeasure_not_const_shift` and
       `Papers.arxiv_2303_13185.not_exists_blumPlainComplexity_busyBeaver_le_const_shift`.
     - Sharp $O(\log n)$-shift invariance for arbitrary Blum complexity measures:
       `Papers.arxiv_2303_13185.exists_blumPlainComplexity_busyBeaver_le`.
4. **Author-noted historical typos in quoted sources**: The survey itself notes minor typos inside
   reproduced historical abstracts and transcripts (e.g., $\Pi(p) = n$ for $\Pi(p) \le n$ in the
   1971 Blum-measure abstract at line 129, value $1$ for $0$ at line 242, $K(\Omega)$ for
   $\log |\Omega|$ at line 436, and $Y$/$M$ in the 1982 $\Delta$-randomness transcript at
   lines 475–479); the Lean definitions implement the authors' clarified mathematical forms.

## Section-to-Module Mapping

| Paper Section (`arXiv:2303.13185v2`) | Lean Module | Principal Declarations (`Papers.arxiv_2303_13185.*`) |
| :--- | :--- | :--- |
| Preliminaries & Endnotes 2, 12 (Kolmogorov–Levin chain rule & mutual-information symmetry) | `PaperLib.Computability.KolmogorovComplexity.Symmetry` | `Computability.plainComplexityPair`, `Computability.plainMutualInfo`, `Computability.abs_plainComplexityPair_sub_add_le_log2`, `Computability.abs_sub_plainMutualInfo_le_log2` |
| Section 1 (Part I): Time-bounded complexity & computational depth | `Papers/arxiv_2303_13185/ResourceBounded.lean` | `univPlainStep`, `plainComplexityBounded`, `exists_computable_slow_decompression`, `plainDepth`, `bennettDepth` |
| Section 1 (Part II): Blum-measure complexity & Gács busy-beaver | `Papers/arxiv_2303_13185/BusyBeaverBlum.lean` | `univPlainCode`, `blumPlainComplexity`, `busyBeaver`, `busyBeaverTime`, `exists_busyBeaver_equiv_busyBeaverTime`, `exists_plainComplexityBounded_busyBeaver_le_computable`, `exists_blumPlainComplexity_busyBeaver_le`, `exists_blumMeasure_not_const_shift` |
| Section 2 (Part I): Finite-set models, two-part codes & deficiencies | `Papers/arxiv_2303_13185/FiniteSetModels.lean` | `encodeFinset`, `decodeFinset`, `plainComplexitySet`, `prefixComplexitySet`, `plainComplexity_le_twoPart`, `prefixComplexity_le_twoPart`, `optDeficiency`, `randDeficiency` |
| Section 2 (Part II): Rational distributions & dyadic level sets | `Papers/arxiv_2303_13185/RationalDistributions.lean` | `IsRatPMF`, `encodeRatDist`, `plainComplexityDist`, `uniformRatDist`, `exists_finset_of_isRatPMF`, `plainComplexity_le_plainComplexityDist_add_log` |
| Sections 2–3: Binary entropy, structure function & sophistication | `Papers/arxiv_2303_13185/StructureFunction.lean` | `wordsWithOnes`, `plainComplexity_le_binEntropy`, `structureFn`, `structureFnLevel`, `minSufficientStat`, `setSophistication`, `progSophistication`, `exists_progSophistication_equiv_setSophistication` |
| Section 3: Stochasticity, non-stochastic strings & selection stability | `Papers/arxiv_2303_13185/Stochasticity.lean` | `IsDeltaRandom`, `card_not_isDeltaRandom_lt`, `IsUncondStochastic`, `IsStochastic`, `exists_nonStochastic_word`, `binEntropy_deficit_selectSubword_le`, `sq_freq_selectSubword_le`, `abs_optDeficiency_sub_randDeficiency_add_cond`, `exists_pair_model_deficiency_separation` |
| Sections 3–4: Vereshchagin–Vitányi model selection | `Papers/arxiv_2303_13185/ModelSelection.lean` | `vereshchagin_vitanyi_level_model_selection`, `vereshchagin_vitanyi_model_selection`, `vereshchagin_vitanyi_model_selection_of_le`, `vereshchagin_vitanyi_converse`, `vereshchagin_vitanyi_epigraph_equiv` |
| Section 4 & Endnote 13: Resource-bounded vs. structure-function equivalence | `Papers/arxiv_2303_13185/ResourceEquivalence.lean` | `plainComplexityBounded_busyBeaver_le_of_finset`, `exists_finset_optDeficiency_of_plainComplexityBounded_busyBeaver`, `plainSublevelTail`, `exists_finset_of_plainSublevelTail`, `bennettDepth_le_busyBeaver_setSophistication`, `setSophistication_le_of_bennettDepth_le_busyBeaver` |
| Section 4 (Part I) & Endnote 13: Epigraphs & canonical Kolmogorov curves | `Papers/arxiv_2303_13185/Curves.lean` | `upperGraph`, `IsWithinNeighborhood`, `resourceCurve`, `optCurve`, `stochCurve`, `stochNatCurve`, `enumUpperGraph`, `exists_enumUpperGraph_optCurve_equiv`, `literalEnumUpperGraph`, `not_global_optCurve_literalEnumUpperGraph_equiv` |
| Section 4 (Part II): Main Theorem of Algorithmic Statistics & curve profiles | `Papers/arxiv_2303_13185/Equivalence.lean` | `main_theorem_algorithmic_statistics`, `rawStructureCurve`, `exists_restrictedUpperGraph_optCurve_rawStructureCurve_equiv`, `exists_natAsString_rawStructureCurve_linear_gap`, `exists_nondegenerate_bimodal_curve_word` |
