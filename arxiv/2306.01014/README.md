# Functional Ghobber–Jaming Uncertainty Principle (`arXiv:2306.01014`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of K. Mahesh Krishna's paper *Functional Ghobber-Jaming Uncertainty Principle* (`arXiv:2306.01014`, staged source `arXiv:2306.01014v1` of 1 June 2023; published in *Math Notes*, 116, 1064–1071, 2024).

## Source & Attribution

- **Title**: *Functional Ghobber-Jaming Uncertainty Principle*
- **Author(s)**: K. Mahesh Krishna
- **Copyright**: Copyright © 2023 K. Mahesh Krishna (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2306.01014 (`arXiv:2306.01014`, `arXiv:2306.01014v1`); DOI: https://doi.org/10.1134/S000143462411018X; Math Notes, 116, 1064-1071 (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope Summary

Every definition, example, theorem, and corollary in `arXiv:2306.01014v1` is formalized with zero `sorry`s under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with Theorem 1.1 proved via `PaperLib`:

- **Section 1 background (`Papers.arxiv_2306_01014.Uncertainty` & `Papers.arxiv_2306_01014.Hilbert`)**:
  - **Theorem 1.1 (Nazarov–Jaming Uncertainty Principle on $L^2(\mathbb{R}^d)$, $d \ge 1$)**: proved via `PaperLib`'s `MeasureTheory.nazarov_jaming_uncertainty` (Nazarov, *Algebra i Analiz* 5(4), 3–66, 1993; Jaming, *J. Approx. Theory* 149(1), 30–41, 2007, Theorem 1) under standard Lean axioms, together with its almost-everywhere support-uniqueness specialization (`[NeZero d]`, matching standard positive-integer dimension $d \ge 1$ where $1/d$ and the unit sphere $S^{d-1}$ are defined).
  - **Theorem 1.2 (Ghobber–Jaming Uncertainty Principle on $\mathbb{C}^n$)**: proved under standard Lean axioms as a specialization of Corollary 2.6.
- **Section 2 main results (`Papers.arxiv_2306_01014.Basic`, `Papers.arxiv_2306_01014.Uncertainty`, & `Papers.arxiv_2306_01014.Hilbert`)** — all proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`):
  - Definition 2.1 (`p`-orthonormal bases for $1 < p < \infty$), the coordinate expansion and $\ell^p$-norm identity, Example 2.2 (canonical $p$-orthonormal basis on $\ell^p([d])$), Theorem 2.3 (characterization of $p$-orthonormal bases via surjective linear isometries $V : \mathcal{X} \simeq \mathcal{X}$), and Theorem 2.4 (isometric isomorphism $\mathcal{X} \simeq \ell^p([n])$).
  - Theorem 2.5 (Functional Ghobber–Jaming Uncertainty Principle, intermediate support lower bound and operator-norm estimate $\|P_N V P_M\| \le o(M)^{1/q} o(N)^{1/p} \max |g_k(\tau_j)|$, and support-uniqueness corollary), Corollary 2.6 (Hilbert-space Ghobber–Jaming Uncertainty Principle), Theorem 2.7 (swapped-basis Functional Ghobber–Jaming Uncertainty Principle), Theorem 2.8 (subset-localized Functional Ghobber–Jaming Uncertainty Principle), Theorem 2.9 (swapped-basis subset-localized Functional Ghobber–Jaming Uncertainty Principle), and concrete non-vacuity and sharpness witnesses on $\ell^3([3])$ and $\mathbb{C}^2$. (Note: Questions 2.10 and 2.11 at the end of Section 2 are open research questions rather than theorem statements.)

### Formalization Notes on Division by Zero

In Theorems 2.8 and 2.9, the paper writes $o(M)^{1/q} o(N)^{1/p} < 1 / \max_{j \in M, k \in N} |g_k(\tau_j)|$. Because real division in Lean satisfies $1 / 0 = 0$, the literal division inequality would become vacuously false whenever $M = \emptyset$, $N = \emptyset$, or $g_k(\tau_j) = 0$ for all $(j, k) \in M \times N$ (a situation realized on $\ell^3([3])$ with $M = N = \{0\}$ and swapped coordinate bases). Accordingly, each uncertainty theorem is provided in both:
1. the unguarded product form $o(M)^{1/q} o(N)^{1/p} \max \cdots < 1$ (valid even when the pairing maximum vanishes), and
2. the division form matching the displayed source inequality, with `[NeZero n]` for the global-maximum theorems (where positivity of the global pairing maximum holds automatically) and an explicit positivity hypothesis `0 < crossPairingMax ... M N` for the subset-localized theorems.

## Module & Declaration Map

| Source Item | Lean Declaration(s) | Module |
|:--- |:--- |:--- |
| Theorem 1.1 | `nazarov_jaming_uncertainty_principle`, `nazarov_jaming_eq_zero_of_ae_support` | `Papers.arxiv_2306_01014.Uncertainty` |
| Theorem 1.2 | `ghobber_jaming_complex`, `ghobber_jaming_complex_div`, `eq_zero_of_support_complex`, `eq_zero_of_support_complex_div` | `Papers.arxiv_2306_01014.Hilbert` |
| Definition 2.1 | `NormedSpace.IsFinitePOrthonormalBasis`, `pOrthonormalBasis_iff_basis_coords` | `Papers.arxiv_2306_01014.Basic` |
| Expansion norm identity | `norm_eq_norm_sum_and_sum_rpow` | `Papers.arxiv_2306_01014.Basic` |
| Example 2.2 | `piLp_isFinitePOrthonormalBasis`, `ell3_fin3_isFinitePOrthonormalBasis` | `Papers.arxiv_2306_01014.Basic` |
| Theorem 2.3 | `interBasisIsometry`, `compLinearIsometryEquiv`, `isFinitePOrthonormalBasis_iff_exists_linearIsometryEquiv` | `Papers.arxiv_2306_01014.Basic` |
| Theorem 2.4 | `equivPiLp`, `exists_linearIsometryEquiv_piLp` | `Papers.arxiv_2306_01014.Basic` |
| Theorem 2.5 | `one_sub_opNorm_mul_norm_le_of_support`, `opNorm_subsetProj_interBasisIsometry_subsetProj_le`, `functional_ghobber_jaming`, `functional_ghobber_jaming_div`, `eq_zero_of_support`, `eq_zero_of_support_div` | `Papers.arxiv_2306_01014.Uncertainty` |
| Corollary 2.6 | `hilbert_ghobber_jaming`, `hilbert_ghobber_jaming_div`, `eq_zero_of_support_hilbert`, `eq_zero_of_support_hilbert_div` | `Papers.arxiv_2306_01014.Hilbert` |
| Theorem 2.7 | `functional_ghobber_jaming_swap`, `functional_ghobber_jaming_swap_div`, `eq_zero_of_support_swap`, `eq_zero_of_support_swap_div` | `Papers.arxiv_2306_01014.Uncertainty` |
| Theorem 2.8 | `functional_ghobber_jaming_subset`, `functional_ghobber_jaming_subset_div`, `eq_zero_of_support_subset`, `eq_zero_of_support_subset_div` | `Papers.arxiv_2306_01014.Uncertainty` |
| Theorem 2.9 | `functional_ghobber_jaming_subset_swap`, `functional_ghobber_jaming_subset_swap_div`, `eq_zero_of_support_subset_swap`, `eq_zero_of_support_subset_swap_div` | `Papers.arxiv_2306_01014.Uncertainty` |
| Intended-domain witnesses | `witness_ell3_fin3`, `witness_complex_fin2`, `witness_functional_ghobber_jaming_div` | `Papers.arxiv_2306_01014.Hilbert` |
