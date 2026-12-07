# Representations of Polynomial Covariance Type Commutation Relations by Piecewise Function Multiplication and Composition Operators

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of the mathematical results of `arXiv:2305.10454v1` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record two mathematical statement discrepancies encountered while formalizing `arXiv:2305.10454v1` (*Representations of polynomial covariance type commutation relations by piecewise function multiplication and composition operators*, by Domingos Djinja, Sergei Silvestrov, and Alex Behakanira Tumwesigye), together with compiling counterexamples on $L_2(\mathbb{R})$ and the repaired equivalences proved in `namespace Papers.arxiv_2305_10454`.

---

### 1. Uncovered Support on $H_j \setminus \bigcup_{i=1}^l G_i$ in Section 3, Corollary 3.4

- **Compiled source location (`arXiv:2305.10454v1`)**: `main.tex`, lines 405–446 (Section 3, unlabelled second corollary after Corollary 3.3, referencing equation `(5)` on lines 248–253).
- **Statement in `arXiv:2305.10454v1`**: For $(A x)(t) = \sum_{i=1}^l \alpha_i a(t) I_{G_i}(t) x(t)$ and $(B x)(t) = \sum_{j=1}^m \beta_j b(t) I_{H_j}(t) x(t)$ on $L_p(\mathbb{R})$ ($1 \le p \le \infty$) with pairwise null-overlapping measurable families $\{G_i\}_{i=1}^l$ and $\{H_j\}_{j=1}^m$, $\beta_j \neq 0$ for all $j \in \{1, \dots, m\}$, and constant polynomial $F_1(z) = \delta_0$, the corollary states that $A B = B F_1(A)$ holds if and only if $\mathrm{supp}(\alpha_i a - \delta_0) \cap \mathrm{supp}\, b \cap (G_i \cap H_j)$ has Lebesgue measure zero for all $i \in \{1, \dots, l\}$ and $j \in \{1, \dots, m\}$.
- **Mathematical analysis**: Equation `(5)` in Proposition 3.1 requires $\tilde{m}(G_i \cap G_{i'}) = 0$ for $i \neq i'$ and $\tilde{m}(H_j \cap H_{j'}) = 0$ for $j \neq j'$, without assuming that $\bigcup_{i=1}^l G_i$ covers $\mathbb{R}$ or $H_j$ up to measure zero. In line 436 (the displayed equation of Corollary 3.4), $A B = B F_1(A)$ reduces to
  $$\sum_{i=1}^l \alpha_i a(t) \beta_j b(t) I_{G_i \cap H_j}(t) = \delta_0 \beta_j b(t) I_{H_j}(t) \quad \text{for almost every } t \in \mathbb{R}.$$
  For $t \in H_j \setminus \bigcup_{i=1}^l G_i$, the left-hand side vanishes whereas the right-hand side equals $\delta_0 \beta_j b(t)$. Consequently, when $\delta_0 \neq 0$ and $H_j \setminus \bigcup_{i=1}^l G_i$ intersects $\mathrm{supp}\, b$ in a set of positive Lebesgue measure, the intersection conditions on $G_i \cap H_j$ can hold while $A B \neq B F_1(A)$.
- **Counterexample in Lean**: `Papers.arxiv_2305_10454.cor_const_monomial_counterexample` in [`PiecewiseLp.lean`](Papers/arxiv_2305_10454/PiecewiseLp.lean) constructs operators $A, B : L_2(\mathbb{R}) \to_L L_2(\mathbb{R})$ with $l = m = 2$, $G_1 = [0, 1]$, $G_2 = [3, 4]$, $H_1 = [0, 2]$, $H_2 = [3, 4]$, $a(t) = b(t) = 1$, $\alpha_i = \beta_j = 1 \neq 0$, and $F_1(z) = 1$ ($\delta_0 = 1$). Every pairwise intersection $\mathrm{supp}(\alpha_i a - \delta_0) \cap \mathrm{supp}\, b \cap (G_i \cap H_j)$ is empty (hence has measure zero), yet $A B \neq B F_1(A)$ on $L_2(\mathbb{R})$ because $(A B x)(t) = 0 \neq x(t) = (B F_1(A) x)(t)$ on $(1, 2]$.
- **Amended statements in Lean**:
  - `Papers.arxiv_2305_10454.piecewiseMulLpOp_comm_const_iff` proves the unconditional characterization without extra covering assumptions: $A B = B F_1(A)$ holds if and only if $\mu(\mathrm{supp}(\alpha_i a - \delta_0) \cap \mathrm{supp}\, b \cap (G_i \cap H_j)) = 0$ for all $i, j$ **and** either $\delta_0 = 0$ or $\mu(\mathrm{supp}\, b \cap (H_j \setminus \bigcup_i G_i)) = 0$ for all $j$.
  - `Papers.arxiv_2305_10454.piecewiseMulLpOp_comm_const_iff_of_ae_cover` proves the stated equivalence under the almost-everywhere covering condition $\forall j,\; \mu(H_j \setminus \bigcup_i G_i) = 0$.

---

### 2. Shifted Indicator Sets in Iterates of the Piecewise Unit-Shift Operator in Section 4, Proposition 4.1

- **Compiled source location (`arXiv:2305.10454v1`)**: `main.tex`, lines 571–616 (Section 4, Proposition 4.1 and its displayed commutation condition).
- **Statement in `arXiv:2305.10454v1`**: For $(A x)(t) = \sum_{i=-\infty}^{\infty} \alpha_i I_{G_i}(t) x(t - 1)$ and $(B x)(t) = \beta x(\gamma t)$ on $L_p(\mathbb{R})$ ($p \ge 1$) with measurable sets $G_i \subseteq \mathbb{R}$ satisfying $\tilde{m}(G_i \cap G_j) = 0$ for $i \neq j$, $\beta \neq 0$, $\gamma > 0$, and monomial $F(z) = \delta z^m$ ($\delta \neq 0$, $m \ge 1$), Proposition 4.1 asserts that $(B A x)(t) = (F(A) B x)(t)$ almost everywhere if and only if
  $$\sum_{i=-\infty}^{\infty} \alpha_i I_{G_i}(\gamma t) x(\gamma t - 1) = \delta \sum_{i=-\infty}^{\infty} \alpha_i^m I_{G_i}(t) x(\gamma t - \gamma m) \quad \text{for almost every } t \in \mathbb{R}.$$
- **Mathematical analysis**: In line 592 of the proof, $(A x)(t - 1)$ inside $(A^2 x)(t) = \sum_{i \in \mathbb{Z}} \alpha_i I_{G_i}(t) (A x)(t - 1)$ is expanded using the unshifted indicator $I_{G_j}(t)$ instead of the shifted indicator $I_{G_j}(t - 1)$. In general, $(A^m x)(t) = \bigl(\prod_{k=0}^{m-1} w(t - k)\bigr) x(t - m)$ almost everywhere for $w(t) = \sum_{i \in \mathbb{Z}} \alpha_i I_{G_i}(t)$, which simplifies to $\bigl(\sum_{i \in \mathbb{Z}} \alpha_i^m I_{G_i}(t)\bigr) x(t - m)$ when the measurable pieces $G_i$ are $1$-periodic up to measure zero (matching the intended $1$-periodicity assumption). Without $1$-periodicity, the displayed condition is not equivalent to $B A x = F(A) B x$.
- **Counterexample in Lean**: `Papers.arxiv_2305_10454.counterexample_prop_piecewiseShift_without_periodicity` in [`InnerSuperposition.lean`](Papers/arxiv_2305_10454/InnerSuperposition.lean) sets $p = 2$, $G_0 = [0, \infty)$ and $G_i = \emptyset$ for $i \neq 0$, $\alpha_0 = 1$ and $\alpha_i = 0$ for $i \neq 0$, $\beta = 1$, $\gamma = 1/2 > 0$, $\delta = 1$, $m = 2$, and $x = I_{[-1, 0]} \in L_2(\mathbb{R})$. Since $\gamma t \ge 0 \iff t \ge 0$ and $\gamma t - 1 = t/2 - 1 = \gamma t - \gamma m$, the displayed equation holds for every $t \in \mathbb{R}$, whereas $(B A x)(t) = 1$ and $(A^2 B x)(t) = I_{[0, \infty)}(t) I_{[0, \infty)}(t - 1) x(t/2 - 1) = 0$ on $[0, 1)$, so $B A x \neq F(A) B x$ in $L_2(\mathbb{R})$.
- **Amended statements in Lean**:
  - `Papers.arxiv_2305_10454.prop_piecewiseShift_monomial_comm_iff_general` proves the exact characterization for arbitrary pairwise null-overlapping measurable families $\{G_i\}_{i \in \mathbb{Z}}$ via the shifted weight product $\prod_{k=0}^{m-1} w(t - k)$.
  - `Papers.arxiv_2305_10454.prop_piecewiseShift_monomial_comm_iff_of_periodic` proves that when each $G_i$ is $1$-periodic up to Lebesgue measure zero (`∀ i : ℤ, ∀ᵐ t ∂volume, t - 1 ∈ G i ↔ t ∈ G i`), the unshifted power sum characterization holds verbatim (instantiated on a non-trivial $1$-periodic partition in `periodicHalfUnitPartition_cubic_comm_witness`).

## Source & Attribution

- **Title**: *Representations of polynomial covariance type commutation relations by piecewise function multiplication and composition operators*
- **Author(s)**: Domingos Djinja, Sergei Silvestrov, Alex Behakanira Tumwesigye
- **Copyright**: Copyright © 2023 Domingos Djinja, Sergei Silvestrov, Alex Behakanira Tumwesigye (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2305.10454 (`arXiv:2305.10454v1` / `arXiv:2305.10454v1`); arXiv math.FA (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This directory formalizes all propositions, lemmas, corollaries, remarks, and concrete examples in `arXiv:2305.10454v1` under standard Lean axioms, with no external megatheorem axioms or conditional open-conjecture hypotheses:

- **Carriers and Operator Algebras**: Lebesgue spaces $L_p(S)$ for $1 \le p \le \infty$ are modeled by Mathlib's `MeasureTheory.Lp ℝ p μ`, spaces of continuous functions $C[\alpha, \beta]$ on compact intervals are modeled by `C(Set.Icc α β, ℝ)`, bounded linear operators are modeled as elements of the Banach algebra `E →L[ℝ] E` (`ContinuousLinearMap`), and polynomial functional calculus $F(A)$ for $F \in \mathbb{R}[X]$ is modeled via `Polynomial.aeval A F`.
- **Covariance Relations**: Both polynomial covariance forms $A B = B F(A)$ (`A * B = B * Polynomial.aeval A F`) and $B A = F(A) B$ (`B * A = Polynomial.aeval A F * B`) are characterized across piecewise indicator multiplication operators, inner superposition (weighted precomposition) operators, wavelet translation and dilation operators, and continuous weighted composition and point-evaluation operators.
- **Statement Discrepancies**: Two statement discrepancies in `arXiv:2305.10454v1` (Section 3, Corollary 3.4 when $\bigcup_i G_i$ does not cover $H_j$ up to measure zero, and Section 4, Proposition 4.1 when the measurable sets $G_i$ are not $1$-periodic) are documented in `## Formalization Notes` alongside compiling $L_2(\mathbb{R})$ counterexamples and sharp repaired equivalences.

## Section-to-Module Mapping

All declarations reside in `namespace Papers.arxiv_2305_10454` under [`Papers/arxiv_2305_10454/`](Papers/arxiv_2305_10454/):

| Paper Section (`arXiv:2305.10454v1`) | Lean Module | Main Results Formalized |
|:--- |:--- |:--- |
| Section 3 & Section 5, Proposition 5.1 | [`PiecewiseLp.lean`](Papers/arxiv_2305_10454/PiecewiseLp.lean) | Bounded $L_p$ multiplication operators (`mulLpOp`, `mulLpOp_eq_iff_ae_eq`), diagonal polynomial covariance (`mulLpOp_comm_aeval_iff`, Proposition 5.1), piecewise indicator multiplication operators (`piecewiseMulLpOp`, Proposition 3.1 `piecewiseMulLpOp_comm_aeval_real_iff`), Example 3.2 four-branch classification (`ex32_comm_iff_cases`, `ex32_fix_nonempty`), same-partition Corollary 3.3 (`piecewiseMulLpOp_comm_same_partition_real_iff`), constant-monomial Corollary 3.4 counterexample and repairs (`cor_const_monomial_counterexample`, `piecewiseMulLpOp_comm_const_iff`, `piecewiseMulLpOp_comm_const_iff_of_ae_cover`), single-piece Corollary 3.5 (`piecewiseMulLpOp_comm_indicator_real_iff`), and Example 3.6 (`ex36_comm_pow_iff`). |
| Section 4 | [`InnerSuperposition.lean`](Papers/arxiv_2305_10454/InnerSuperposition.lean) | Degenerate $B = 0$ and $A = 0$ characterizations (`zero_mul_eq_aeval_mul_zero`, `mul_zero_eq_aeval_zero_mul_iff`), countable piecewise unit-shift operators (`piecewiseShiftLpOp`), Proposition 4.1 general shift-product characterization, $1$-periodic characterization, and non-periodic $L_2(\mathbb{R})$ counterexample (`prop_piecewiseShift_monomial_comm_iff_general`, `prop_piecewiseShift_monomial_comm_iff_of_periodic`, `counterexample_prop_piecewiseShift_without_periodicity`), inner superposition operators (`innerSuperpositionLpOp`) and Proposition 4.2 (`prop_innerSuperposition_monomial_comm_iff`), and Example 4.3 wavelet operators (`waveletShiftLpOp`, `waveletDilateLpOp`, `waveletDilate_one_div_mul_waveletShift`, `waveletDilate_half_mul_waveletShift_two`). |
| Section 5.1 (`Representations by operators on C[α, β]`) | [`WeightedCompositionCont.lean`](Papers/arxiv_2305_10454/WeightedCompositionCont.lean) | Continuous weighted composition (`weightedCompContOp`), multiplication (`mulContOp`), and point-evaluation multiplication (`evalMulContOp`) operators on `C(Set.Icc α β, ℝ)`, Proposition 5.2 (`weightedCompContOp_comm_monomial_apply_iff`, `weightedCompContOp_comm_monomial_eq_iff_of_orbit_eq`), Lemma 5.3 (`support_inter_eq_empty_of_volume_image_eq_zero`), Proposition 5.4 (`evalMulContOp_mul_mulContOp_apply_iff`), Corollaries 5.5, 5.7, 5.8, and 5.11 with Examples 5.6, 5.9, 5.10, and 5.12 (`B = M_b` multiplication case), and Proposition 5.13, Examples 5.14–5.15 (including $B A_\nu - A_\nu B = B$), and Corollary 5.16 (`A = M_a` multiplication case). |
