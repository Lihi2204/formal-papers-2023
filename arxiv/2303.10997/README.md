# On the invariance of the arithmetic mean with respect to generalized Bajraktarević means

- **Authors**: Richárd Grünwald, Zsolt Páles
- **Reference**: *Acta Math. Hungar.* **166**(2) (2022), 594–613, DOI `10.1007/s10474-022-01230-5`, `arXiv:2303.10997v1` (formalized from the compiled text in `main.tex`)
- **Umbrella module**: [`Papers/arxiv_2303_10997.lean`](Papers/arxiv_2303_10997/) (`Papers.arxiv_2303_10997`)

## Source & Attribution

- **Title**: *On the invariance of the arithmetic mean with respect to generalized Bajraktarevi\'c means*
- **Author(s)**: Rich\'ard Gr\"unwald and Zsolt P\'ales
- **Source**: [https://arxiv.org/abs/2303.10997](https://arxiv.org/abs/2303.10997) (latest arXiv record: [`arXiv:2303.10997v1`](https://arxiv.org/abs/2303.10997v1), 2023-03-20); DOI: [10.1007/s10474-022-01230-5](https://doi.org/10.1007/s10474-022-01230-5); Journal reference: Acta Math. Hungar. 166(2) 2022, 594-613
- **Copyright**: Copyright © 2023 Rich\'ard Gr\"unwald and Zsolt P\'ales (retained by the original author(s) / copyright holder(s) under CC BY 4.0).
- **Source Paper License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original preprint is provided under CC BY 4.0 subject to its disclaimer of warranties and limitation of liability (Section 5 of [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2303_10997.lean` and `Papers/arxiv_2303_10997/**/*.lean`) and accompanying `README.md` (`## Formalization Notes`) are a modified, adapted work generated autonomously by AI from the source preprint: informal definitions, lemmas, and theorems were translated into Lean 4 declarations with machine-checked proofs (and statement discrepancies recorded under `## Formalization Notes`). Nothing in this formalization implies endorsement by, or affiliation with, the original authors or copyright holders.

## Scope

This formalization covers **every** theorem, lemma, and corollary in the compiled source `main.tex` (`arXiv:2303.10997v1`, Sections 1–6), proved entirely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero external axioms, and zero conditional assumptions.

All definitions and theorems live inside `namespace Papers.arxiv_2303_10997` and operate directly on canonical Mathlib and PaperLib carriers over `ℝ` (`Real.IsOpenInterval`, `Real.bajraktarevicMean`, `Real.intervalInv`, `Real.IsStrictMeanOn`, `ContDiffOn`, `iteratedDeriv`, `LinearIndependent`, `IsNowhereDense`, `Dynamics.schwarzian`, `partialFst`, `partialSnd`). As remarked by the authors in Section 1 of the source article (`main.tex:114-115`), the case in which $p_1 = p_2$ holds on a subinterval of $I$ remains an open mathematical problem; accordingly, Theorem 10 (, `main_theorem`) explicitly assumes that $\{x \in I \mid p_0(x) = p_1(x)\}$ is nowhere dense in $I$. One repairable statement omission in Section 6 (the omitted hypothesis `(14)` /  in Lemma 9 ) is documented with a compiling counterexample and repaired theorem under `## Formalization Notes` below.

## Module and Source Mapping

| Compiled source section / labels | Lean module | Main declarations |
| :--- | :--- | :--- |
| Shared definitions, diagonal, weight sums, `bajraktarevicMean2`, `DiffOrderOn`, `genSin`/`genCos`, `IsSecondOrderConstSolOn`, separate regularity, `IsArithmeticInvariantOn` | [`Defs.lean`](Papers/arxiv_2303_10997/Defs.lean) | `diag`, `diagMap`, `weightSum`, `bajraktarevicMean2`, `DiffOrderOn`, `genSin`, `genCos`, `IsSecondOrderConstSolOn`, `IsSeparatelyContinuousOn`, `IsSeparatelyDiffOrderOn`, `IsSeparatelyContDiffOn`, `IsArithmeticInvariantOn` |
| Auxiliary 1D interval calculus, inverse regularity, and `DiffOrderOn` closure rules | [`IntervalCalculus.lean`](Papers/arxiv_2303_10997/IntervalCalculus.lean) | `isOpenInterval_mem_nhds`, `eq_const_of_deriv_eq_zero`, `eqOn_iteratedDeriv`, `DiffOrderOn` closure and inverse regularity lemmas |
| Fundamental solution basis `genSin`/`genCos`, Wronskian constancy, and $F'' = \gamma F$ linear independence (`LinearIndependent ℝ ![I.domRestrict u, I.domRestrict v]`) | [`SecondOrderODE.lean`](Papers/arxiv_2303_10997/SecondOrderODE.lean) | `genSin`/`genCos` derivatives and series, `IsSecondOrderConstSolOn` solution-space characterization, `wronskian_ne_zero_of_linearIndependent'` |
| Section 1, Section 2 (Lemma 1 , , ) | [`MeansRegularity.lean`](Papers/arxiv_2303_10997/MeansRegularity.lean) | `bajraktarevicMean2_apply`, `isStrictMeanOn_bajraktarevicMean_two`, `lemma1_part_i`, `lemma1_part_ii_diffOrderOn`, `lemma1_part_ii_contDiffOn`, `contDiffOn_bajraktarevicMean2` |
| Section 3 (Lemma 2 , Corollary 3 ) | [`SchwarzianODE.lean`](Papers/arxiv_2303_10997/SchwarzianODE.lean) | `exists_sign_mul_deriv_pos`, `exists_pos_sol_pair_of_schwarzian_eq`, `schwarzian_eq_neg_two_mul_iff`, `schwarzian_eq_zero_iff_moebius` |
| Section 1, Section 4 (Theorem 4 , ) | [`Sufficiency.lean`](Papers/arxiv_2303_10997/Sufficiency.lean) | `sufficiency_theorem` |
| Slice partial differentiability & open-set partial-derivative linearity supporting Sections 5–6 | [`SliceCalculus.lean`](Papers/arxiv_2303_10997/SliceCalculus.lean) | `HasPartialFstAt`, `HasPartialSndAt`, `HasPartialOrdOn`, open-set additivity & coordinate-sum identities |
| Section 5 (Theorem 5 , parts (i)–(iii)) | [`PartialDerivatives.lean`](Papers/arxiv_2303_10997/PartialDerivatives.lean) | `theorem5_part_i_fst`, `theorem5_part_i_snd`, `theorem5_part_i`, `theorem5_part_ii`, `theorem5_part_iii` |
| Section 5 (Theorem 5 , part (iv)) | [`FourthOrderDerivative.lean`](Papers/arxiv_2303_10997/FourthOrderDerivative.lean) | `hasDerivAt_schwarzian_on`, `theorem5_part_iv_diffOrderOn`, `theorem5_part_iv` |
| Section 6 (Lemmas 6–9 , , , ) | [`NecessaryConditions.lean`](Papers/arxiv_2303_10997/NecessaryConditions.lean) | `lemma1OC`, `lemma2OC`, `lemma3OC`, `lemma4OC` (with `(14)` /  restored) |
| Section 6 (Counterexample to un-repaired Lemma 9  without `(14)`) | [`Lemma4OCCounterexample.lean`](Papers/arxiv_2303_10997/Lemma4OCCounterexample.lean) | `counterexample4OCDomain`, `counterexample4OCF`, `counterexample4OCG`, `counterexample4OCP`, `counterexample4OCQ`, `lemma4OC_counterexample`, `not_lemma4OC_without_oneOC` |
| Section 6 (Theorem 10 , ) | [`MainTheorem.lean`](Papers/arxiv_2303_10997/MainTheorem.lean) | `isNowhereDense_preimage_val_iff_of_isOpen`, `eq_zero_of_isNowhereDense_subset`, `main_theorem`, `main_theorem_witness` |

## Joint Hypothesis Consistency and Witness

The main characterization theorem `Papers.arxiv_2303_10997.main_theorem` states the pairwise equivalence (`List.TFAE`) of four conditions under `hI : Real.IsOpenInterval I`, `hf : ContDiffOn ℝ 4 f I`, `hg : ContDiffOn ℝ 4 g I`, nonvanishing `deriv f` and `deriv g`, positive weight families `p, q : Fin 2 → ℝ → ℝ` (`∀ k, ∀ x ∈ I, 0 < p k x` and `∀ k, ∀ x ∈ I, 0 < q k x`), `ContDiffOn ℝ 2` weights `p 0, p 1`, and nowhere dense coincidence set `{x ∈ I | p 0 x = p 1 x}`:

1. Global invariance `IsArithmeticInvariantOn f g p q I (I ×ˢ I)`.
2. Local invariance on an open neighborhood `U ⊆ I ×ˢ I` of `diag I`.
3. `ContDiffOn ℝ 2` regularity of `q 0, q 1` together with the first- through fourth-order diagonal partial-derivative system .
4. Representation `f = u / v`, `g = w / z`, `p 0 * q 0 = p 1 * q 1 = v * z` by linearly independent (`LinearIndependent ℝ ![I.domRestrict u, I.domRestrict v]` and `LinearIndependent ℝ ![I.domRestrict w, I.domRestrict z]`) positive-denominator solution pairs of $F'' = \gamma F$ for some $\gamma \in \mathbb{R}$.

`Papers.arxiv_2303_10997.main_theorem_witness` verifies that all hypotheses and all four equivalent conditions of `main_theorem` hold simultaneously on a concrete non-degenerate example on `Set.univ`:
`f(x) = sinh(x) / cosh(x)`, `g(x) = -sinh(x) / cosh(x)`, `p(x) = ![1 + x², 1]` (with nonempty nowhere dense coincidence set `{0}`), and `q(x) = ![cosh²(x) / (1 + x²), cosh²(x)]` with parameter `γ = 1`.

## Formalization Notes

### 1. Omitted Hypothesis `(14)` in Lemma 9

- **Source location**: `main.tex:609-620` (`arXiv:2303.10997v1`), Section 6, Lemma 9 (, equations `(21)`  and `(22)` ; proof at lines 622–661; theorems, corollaries, and lemmas share the same counter in the source).
- **Statement discrepancy**: The stated hypotheses of Lemma 9 require $f, g : I \to \mathbb{R}$ to be four times differentiable with nonvanishing first derivatives on a nonempty open interval $I$, $p = (p_1, p_2), q = (q_1, q_2) : I \to \mathbb{R}_+^2$ to be twice differentiable, conditions `(16)` and `(18)` to hold on $I$, and
  $$\partial_1^2 \partial_2^2 A_{f,p} + \partial_1^2 \partial_2^2 A_{g,q} = 0$$
  to hold on $\mathrm{diag}(I^2)$, without listing the first-order weight-balance condition `(14)`:
  $$\frac{p_1}{p_0} = \frac{q_2}{q_0} \qquad\text{and}\qquad \frac{p_2}{p_0} = \frac{q_1}{q_0}.$$
  In the proof (lines 637–660), however, the argument invokes identities `(20)` (: $p_1 p_2 / p_0^2 = q_1 q_2 / q_0^2$, $(p_1 - p_2) / p_0 = (q_2 - q_1) / q_0$) and `(19)`, all of which rely on `(14)`. When `(14)` is omitted, both conclusions `(21)` and `(22)` (: $(p_1 - p_2)(S(f)' + S(g)') = 0$) can fail even for $C^\infty$ functions satisfying all standing assumptions of the paper.
- **Counterexample (`Papers/arxiv_2303_10997/Lemma4OCCounterexample.lean`)**: Take $I = (0, \infty)$ (`counterexample4OCDomain`), $f(x) = x^{16}$ (`counterexample4OCF`), $g(x) = x^{-14}$ (`counterexample4OCG`), and constant positive weights
  $$p = (\sqrt{349} + 13,\ \sqrt{349} - 13), \qquad q = (\sqrt{349} - 17,\ \sqrt{349} + 17)$$
  (`counterexample4OCP`, `counterexample4OCQ`). Since $13, 17 < \sqrt{349}$, all four weights are strictly positive on $I$, with $p_1 p_2 = 180$, $q_1 q_2 = 60$, and $p_0 = q_0 = 2\sqrt{349}$.
  - `(16)` holds identically on $(0, \infty)$ since $p_1 p_2$ and $q_1 q_2$ are constant and $f''(x)/f'(x) + g''(x)/g'(x) = 15/x - 15/x = 0$.
  - `(18)` holds identically on $(0, \infty)$ since $S(f)(x) = -\frac{255}{2x^2}$, $S(g)(x) = -\frac{195}{2x^2}$, and $(p_1 - p_2) S(f)(x) + (q_1 - q_2) S(g)(x) = (26(-255) - 34(-195))/(2x^2) = 0$.
  - $\partial_1^2 \partial_2^2 A_{f,p} + \partial_1^2 \partial_2^2 A_{g,q} = 0$ holds identically on $\mathrm{diag}(I^2)$ by Theorem 5(iv).
  - `(14)` fails since $p_1 / p_0 = (\sqrt{349} + 13)/(2\sqrt{349}) \ne (\sqrt{349} + 17)/(2\sqrt{349}) = q_2 / q_0$.
  - At $x = 1 \in I$, the left-hand side of `(21)` evaluates to $1350 \ne 0$ and $(p_1 - p_2)(S(f)'(1) + S(g)'(1)) = 11700 \ne 0$, violating `(22)`. The concrete witness and formal disproof under standard Lean axioms are proved in `Papers.arxiv_2303_10997.lemma4OC_counterexample` and `Papers.arxiv_2303_10997.not_lemma4OC_without_oneOC`.
- **Repaired statement (`Papers.arxiv_2303_10997.lemma4OC`)**: Restoring `(14)` to the hypotheses of Lemma 9 makes both `(21)` and `(22)` hold, as proved in `Papers.arxiv_2303_10997.lemma4OC`. Theorem 10 (, `Papers.arxiv_2303_10997.main_theorem`) is unaffected because its implication `(iii) ⇒ (iv)` already obtains `(14)` from Lemma 6 (, `Papers.arxiv_2303_10997.lemma1OC`).
