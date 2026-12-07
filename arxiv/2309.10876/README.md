# Formalization of `arXiv:2309.10876`: *On Vizing's problem for triangle-free graphs*

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free, **standard Lean axioms** Lean 4 formalization of:

> Ross J. Kang and Matthieu Rosenfeld, *On Vizing's problem for triangle-free graphs*,
> `arXiv:2309.10876v4` (2023; v4 revised 2025-09-05, `vizingq.tex`).

## Formalization Notes

Ross J. Kang and Matthieu Rosenfeld, *On Vizing's problem for triangle-free graphs*,
`vizingq.tex`.

### Note 1: `\min` vs `\max` Typographical slip in Lemma 5 and Jensen Step

1. **Exact source location**:
   - `vizingq.tex`, Lemma 5 (lines 124–131):
     > For all $c > 0$, $a > 0$ and $b > 1$, the function
     > $z \mapsto \min\left\{0, c z \left(1 - \frac{1}{b}\right)^{ab/z}\right\}$ is convex.
   - `vizingq.tex`, Section 2, proof of the counting lemma
     (lines 207–212), which invokes Lemma 5 on
     $\min\left\{0, (k(v) - |B|)\left(1 - \frac{1}{t+1}\right)^{\frac{(t+1)(\deg(v) - |B|)}{k(v) - |B|}}\right\}$.

2. **Mathematical diagnosis and counterexample**:
   For all $c > 0$, $a > 0$, and $b > 1$, we have $0 < 1 - \frac{1}{b} < 1$, so
   $\left(1 - \frac{1}{b}\right)^{ab/z} > 0$ for every $z \in \mathbb{R}$. Consequently, the literal
   expression
   $$f_{\min}(z) := \min\left\{0, c z \left(1 - \frac{1}{b}\right)^{ab/z}\right\}$$
   satisfies:
   - $f_{\min}(z) < 0$ for all $z < 0$ (for instance at $z_1 = -ab < 0$,
     $f_{\min}(-ab) = -c a b \left(1 - \frac{1}{b}\right)^{-1} < 0$),
   - $f_{\min}(z) = 0$ for all $z \ge 0$ (in particular $f_{\min}(0) = 0$ and $f_{\min}(ab) = 0$).

   At the midpoint $0 = \frac{1}{2}(-ab) + \frac{1}{2}(ab)$,
   $$f_{\min}(0) = 0 > \frac{1}{2} f_{\min}(-ab) + \frac{1}{2} f_{\min}(ab) = \frac{1}{2} f_{\min}(-ab),$$
   refuting convexity on $\mathbb{R}$ for **every** choice of $c > 0$, $a > 0$, and $b > 1$ (and in
   particular for the concrete witness $c = 1$, $a = 1$, $b = 2$). Moreover, on $[0, +\infty)$ the
   literal $\min$ function vanishes identically, so lines 210–212 would bound $\mathbb{E}[\mathbf{X}]$
   below by $0$ rather than the positive quantity $\ge \ell \ge 1$ in lines 217–219. Both the
   authors' second-derivative calculation on $(0, +\infty)$ in lines 128–130 and the nonnegativity
   clamp $\mathbf{X} \ge \max\{0, \dots\}$ in Hurley and Pirot's method correspond to $\max$ rather
   than $\min$.

3. **Compiling Lean disproofs** (`Papers/arxiv_2309_10876/Convexity.lean`):
   - `Papers.arxiv_2309_10876.not_convexOn_univ_hurleyPirotLiteralMinFn`: proves that for all
     `0 < c`, `0 < a`, and `1 < b`,
     `¬ ConvexOn ℝ Set.univ (Papers.arxiv_2309_10876.hurleyPirotLiteralMinFn c a b)`.
   - `Papers.arxiv_2309_10876.exists_pos_not_convexOn_univ_hurleyPirotLiteralMinFn`: concrete
     counterexample witness (`c = 1`, `a = 1`, `b = 2`) satisfying `0 < c ∧ 0 < a ∧ 1 < b` and
     giving a counterexample to convexity on `ℝ`.
   - `Papers.arxiv_2309_10876.hurleyPirotLiteralMinFn_eq_zero_of_nonneg`: proves that for `0 ≤ c`,
     `1 < b`, and `0 ≤ z`, `Papers.arxiv_2309_10876.hurleyPirotLiteralMinFn c a b z = 0`.

4. **Sharp amended theorem** (`Papers/arxiv_2309_10876/Convexity.lean`):
   Replacing `\min` with `\max` defines
   `Papers.arxiv_2309_10876.hurleyPirotConvexFn c a b z := max 0 (c * z * (1 - 1 / b) ^ (a * b / z))`,
   for which we prove:
   - `Papers.arxiv_2309_10876.convexOn_univ_max_zero_mul_rpow_div` and
     `Papers.arxiv_2309_10876.convexOn_univ_hurleyPirotConvexFn`: convexity on `Set.univ : Set ℝ`
     (and `Papers.arxiv_2309_10876.convexOn_Ioi_hurleyPirotConvexFn` on `(0, +∞)`),
   - `Papers.arxiv_2309_10876.monotone_hurleyPirotConvexFn`: global monotonicity on `ℝ`,
   - `Papers.arxiv_2309_10876.hurleyPirotConvexFn_sum_div_card_le`: finite uniform-average Jensen
     inequality used in the proof of the Section 2 counting lemma (with zero changes to the
     statement of any downstream lemma or theorem in the paper).

## Source & Attribution

- **Title**: *On Vizing's problem for triangle-free graphs*
- **Author(s)**: Ross J. Kang, Matthieu Rosenfeld
- **Copyright**: Copyright © 2023–2025 Ross J. Kang, Matthieu Rosenfeld (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2309.10876v4 (`arXiv:2309.10876v4`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Open Conjectures

Open problems stated in the paper are formalized as `Prop` definitions (none assumed as hypotheses),
paired with logical implications and unconditional special-case/sharpness theorems:

- Conjecture 2 (Vizing's triangle-free conjecture): imported from
  `PaperLib.Combinatorics.SimpleGraph.ReedConjecture` as
  `SimpleGraph.SatisfiesVizingTriangleFreeBound` and `SimpleGraph.VizingTriangleFreeConjecture`.
- Conjecture 3 (the $5$-regular triangle-free $\chi \le 4$ case):
  `Papers.arxiv_2309_10876.VizingTriangleFreeFiveRegularConjecture` (`MainResults.lean`), proved
  implied by `SimpleGraph.VizingTriangleFreeConjecture`.
- Conjecture 13 ($C_4$-free Vizing conjecture):
  `Papers.arxiv_2309_10876.SatisfiesC4FreeVizingBound` and
  `Papers.arxiv_2309_10876.C4FreeVizingConjecture` (`MainResults.lean`), with unconditional proofs
  for bipartite graphs, $\Delta \le 4$, and $C_5$ plus $K_4$ sharpness.

For the Lemma 5 $\min$/$\max$ repair and its counterexamples in `Convexity.lean` (with all
downstream lemma and theorem statements holding verbatim), see `## Formalization Notes`.

## Module Layout

| Module | Scope & Source Correspondence |
|:--- |:--- |
| `PaperLib.Combinatorics.SimpleGraph.ReedConjecture` | Layer 3: Reed's bound, Vizing's triangle-free bound, `SatisfiesVizingTriangleFreeBound`, `VizingTriangleFreeConjecture` (Conjecture 2), unconditional Brooks base cases ($\Delta \le 4$, bipartite, $\Delta \le \omega + 2$), and $C_5$ / Petersen $K(5, 2)$ tightness witnesses |
| `PaperLib.Combinatorics.SimpleGraph.AlonTarsi` | Layer 3: Equitable orientations, balanced subdigraph parity counts, Alon–Tarsi list-coloring theorem via Combinatorial Nullstellensatz, bipartite $(\lceil \deg / 2 \rceil + 1)$-list coloring (Theorem 9), and $K_{3,3}$ sharpness |
| `Papers.arxiv_2309_10876.Convexity` | Lemma 5 (lines 124–131): literal $\min$ disproofs and repaired $\max$ convexity, monotonicity, and finite uniform-average Jensen inequality |
| `Papers.arxiv_2309_10876.PropertyP` | Section 2 Property `(P)` (`HasPropertyPAt`, `HasPropertyP`, lines 153–157), Lemma 8 verification for $(524, 8, 1)$ (lines 222–240) with sharpness at $\Delta_0 = 523$, and asymptotic $(1 + \varepsilon)\Delta / \log\Delta$ Property `(P)` witness |
| `Papers.arxiv_2309_10876.CountingBound` | Section 1.1 list-coloring preliminaries (`IsVertexListAssignment`, `IsLocalListAssignment`, `availColors`, `ProperListColoring`, `listColoringCount`, lines 92–110) and the Hurley–Pirot–Rosenfeld inductive nominal-degree counting engine (lines 159–220) |
| `Papers.arxiv_2309_10876.BipartiteAsymmetric` | Section 3 (lines 243–499): `(k_A, k_B)`-choosability, Theorem 10 (`IsBipartiteWith.isBipartiteChoosable_ceil_half_add_one`), Alon–Cambie–Kang Lemma 11 (`IsBipartiteWith.isBipartiteChoosable_of_ack_lll`), Table 1 (`ackTableOne`), and Theorem 12 (`IsBipartiteWith.isBipartiteChoosable_ceil_half_add_one_of_asym`) |
| `Papers.arxiv_2309_10876.MainResults` | Theorem 6 (`hasListColoring_of_cliqueFree_three_of_forall_524_le_degree`) and its counting lemma (`HasPropertyP.le_div_listColoringCount_induce_compl`), Theorem 4 (`satisfiesVizingTriangleFreeBound_of_524_le_maxDegree`), Theorem 1 (`eventually_chromaticNumber_le_molloy` + Footnote 1 `maxChromaticTriangleFree`), Theorem 9 (`IsBipartite.hasListColoring_of_isLocalListAssignment_ceil_half_add_one`), Conjectures 3 & 13, and joint non-vacuity on $K_{524, 524}$ |
| `Papers.arxiv_2309_10876` | Umbrella module re-exporting the complete formalization |
