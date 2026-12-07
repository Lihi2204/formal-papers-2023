# Error Term in the Cohen-Lenstra Heuristic via Random Matrix Approach

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Yue Xu and Xiuwu Zhu, *Error term in the Cohen-Lenstra heuristic via random matrix approach* (`arXiv:2308.02232`).

## Formalization Notes

Formalization notes and statement/proof discrepancies observed while formalizing Yue Xu and
Xiuwu Zhu, *Error term in the Cohen-Lenstra heuristic via random matrix approach*
(`arXiv:2308.02232`, `Error_term.tex`).

1. **Section 2.2, Spectral theorem, item (5) (`Error_term.tex`, line 473)**
   - **Source statement**: For a compact bounded self-adjoint linear operator $T$ on an
     infinite-dimensional separable complex Hilbert space $X$, item (5) states unconditionally
     that "all eigenspaces of $T$ are finite-dimensional."
   - **Note**: On an infinite-dimensional Hilbert space, a compact self-adjoint operator
     always has finite-dimensional eigenspaces for nonzero eigenvalues $\lambda \neq 0$, whereas
     the $0$-eigenspace $\ker(T)$ can be infinite-dimensional (indeed all of $X$ when $T = 0$).
   - **Formal counterexample and repair**:
     [`spectralTheorem_part5_zero_counterexample`](Papers/arxiv_2308_02232/SpectralMarkov.lean) constructs the zero
     operator $T = 0$ on the infinite-dimensional separable complex Hilbert space $\ell^2(\mathbb{N}, \mathbb{C})$, verifying compactness, self-adjointness, and infinite dimensionality of the $0$-eigenspace. The true theorem for nonzero eigenvalues is formalized in [`finiteDimensional_eigenspace_ne_zero`](Papers/arxiv_2308_02232/SpectralMarkov.lean).

2. **Section 2.2, Spectral convergence theorem (`thm:main_thm_spec`, `Error_term.tex`, lines 492–500)**
   - **Source statement**: For a compact reversible irreducible aperiodic Markov operator $P$
     on $\ell^2(\pi)$ and any $\mu \in \ell^2(\pi)$, line 492 states that the implicit constant
     in $\|\mu P^n - \sum_{i=0}^k \lambda_i^n \mu_i\|_{tv} = O(|\lambda_{k+1}|^n)$ is strictly
     less than $\|\mu\|_\pi$. In addition, lines 495–496 distinguish $|\lambda_1| > |\lambda_2|$
     from $|\lambda_1| = |\lambda_2|$ without explicitly separating eigenvalue multiplicity from
     distinct eigenvalues $\lambda_2 = -\lambda_1$, and line 499 writes $(\mu \cdot \mathbf{1})^2$
     without absolute value for complex $\mu \in \ell^2(\pi)$.
   - **Note**: The non-strict bound $\le \|\mu\|_\pi$ (and $\le (\|\mu\|_\pi^2 - |\mu \cdot \mathbf{1}|^2)^{1/2}$) holds universally, while strict inequality $<$ fails at $\mu = 0$ (where both sides equal $0$) and also on nontrivial compact reversible irreducible aperiodic Markov chains with $k = 0$ and a tight rank-two transition matrix.
   - **Formal counterexample and repair**:
     [`main_thm_spec_strict_bound_counterexample`](Papers/arxiv_2308_02232/SpectralMarkov.lean) exhibits both $\mu = 0$
     and a concrete irreducible, aperiodic, compact reversible Markov kernel on $\mathbb{N}$
     with stationary distribution $\pi(n) = 2^{-(n+1)}$, eigenvalues $\{1, 1/3, 0\}$, and
     a unit-norm mean-zero vector $\mu$ for which
     $\|\mu P^n - \mu_0\|_{tv} = \|\mu\|_\pi (1/3)^n$ for every $n \in \mathbb{N}$. The repaired
     non-strict inequalities and distinct-eigenvalue pair theorem are formalized in
     [`tvNorm_pow_sub_sum_proj_le`](Papers/arxiv_2308_02232/SpectralMarkov.lean),
     [`abs_tvNorm_pow_sub_pi_sub_proj_le`](Papers/arxiv_2308_02232/SpectralMarkov.lean), and
     [`abs_tvNorm_pow_sub_pi_sub_pair_proj_le`](Papers/arxiv_2308_02232/SpectralMarkov.lean).

3. **Section 4.1, Proof of Corollary `cor:uniform` (`Error_term.tex`, line 807)**
   - **Source statement**: In the final calculation of the proof of `cor:uniform`,
     the source writes $(\|\delta_0\|_\pi^2 - (\delta_0 \cdot \mathbf{1})^2)^{1/2} = (\pi_m(0)^{-2} - 1)^{1/2}$.
   - **Note**: Because $\|\delta_0\|_{\pi_m}^2 = \sum_{i \ge 0} |\delta_0(i)|^2 / \pi_m(i) = \pi_m(0)^{-1}$
     and $\delta_0 \cdot \mathbf{1} = 1$, the exact value is $(\pi_m(0)^{-1} - 1)^{1/2}$. Since
     $0 < \pi_m(0) < 1$ for all $q > 1$ and $m > -1$, one has
     $\pi_m(0)^{-1} - 1 < \pi_m(0)^{-2} - 1$, so the larger constant $(\pi_m(0)^{-2} - 1)^{1/2}$
     stated in Corollary `cor:uniform` and Theorem `thm:main_thm0` remains valid as a strict
     upper bound.
   - **Formal counterexample and repair**:
     [`cor_uniform_norm_sq_erratum_counterexample`](Papers/arxiv_2308_02232/UniformAsymptotics.lean) proves
     $\|\delta_0\|_{\pi_m}^2 - |\delta_0 \cdot \mathbf{1}|^2 = \pi_m(0)^{-1} - 1 < \pi_m(0)^{-2} - 1$
     for all $q > 1$ and $m > -1$. Both the sharper $(\pi_m(0)^{-1} - 1)^{1/2}$ bounds
     ([`cor_uniform_le`](Papers/arxiv_2308_02232/UniformAsymptotics.lean), [`main_thm0_le`](Papers/arxiv_2308_02232/PadicCokernel.lean)) and the
     paper's $(\pi_m(0)^{-2} - 1)^{1/2}$ bounds ([`cor_uniform`](Papers/arxiv_2308_02232/UniformAsymptotics.lean),
     [`main_thm0`](Papers/arxiv_2308_02232/PadicCokernel.lean)) are formalized.

4. **Section 4.3, Proof of Theorem `thm:sym_spec` (`Error_term.tex`, lines 994–996)**
   - **Source statement**: Inside the completeness proof for $P_{\sym}$, the source defines
     $\mu_{\mathrm{even}} = (\mu(0), \mu(2), \dots)$ and $\mu_{\mathrm{odd}} = (\mu(1), \mu(3), \dots)$
     from $\mu \perp \{\pi_{\sym}, \pi_{\sym} \circ (\pm q^k) : k \ge 1\}$, claims that they are
     orthogonal to $\overline{\bigoplus_{k \ge 1} V_{(q^2)^{-k}}}$ in $\ell^2(\pi_0(q^2))$, and
     deduces $\mu_{\mathrm{even}}, \mu_{\mathrm{odd}} \in \langle \pi_0(q^2) \rangle$ by
     analogy with Lemma `lem:key_lemma`.
   - **Note**: The condition $\sum_{i=0}^\infty v(i)(q^2)^{ki} = 0$ for $k \ge 1$ alone
     (without $k = 0$) neither implies orthogonality to $V_{(q^2)^{-1}}$ (whose spanning vector
     combines $\pi_0(q^2)$ and $\pi_0(q^2) \circ q^2$) nor forces $v \in \langle \pi_0(q^2) \rangle$.
     Theorem `thm:sym_spec` itself holds as stated and is proved directly in Lean by applying
     [`key_lemma_seq`](Papers/arxiv_2308_02232/UniformChain.lean) to $\mu_{\mathrm{odd}}$ and $\mu_{\mathrm{even}}$
     after decoupling into $\pi_m$ with $m = \pm 1/2$.
   - **Formal counterexample and repair**:
     [`sym_spec_proof_even_part_erratum_counterexample`](Papers/arxiv_2308_02232/SymmetricChain.lean) proves for every
     $q > 1$ that the Euler sequence $v(i) = b_i(q^2)$ lies in $\ell^2(\pi_0(q^2))$ and
     satisfies $\sum_{i=0}^\infty v(i) (q^2)^{ki} = 0$ for all $k \ge 1$, yet has nonzero
     inner product with the $(q^2)^{-1}$-eigenvector and does not lie in $\mathbb{C} \cdot \pi_0(q^2)$.

5. **Section 4.4, Proof of the alternating spectral theorem (`Error_term.tex`, line 1114)**
   - **Source statement**: In proving spectral completeness for $P_{\alt}$, the source states
     that if $\mu \in \ell^2(\pi_{\alt})$ satisfies
     $\sum_{i=0}^\infty |\mu(i)|^2 (q^2)^{i^2 + i/2} < \infty$ and
     $\sum_{i=0}^\infty \mu(i)(q^2)^{ki} = 0$ for all $k \ge 1$, then $\mu = 0$ by Lemma `lem:key_lemma`.
   - **Note**: Lemma `lem:key_lemma` requires the vanishing condition for all $k \ge 0$,
     including $k = 0$. Without $k = 0$, nonzero sequences in $\ell^2(\pi_{\alt})$ can satisfy
     the weight bound and vanish for all $k \ge 1$. When orthogonality to the $1$-eigenvector
     $\pi_{\alt}$ (i.e. $k = 0$) is retained, the conclusion $\mu = 0$ holds and yields the
     stated spectral theorem for $P_{\alt}$ and $Q_{\alt}$.
   - **Formal counterexample and repair**:
     [`alt_spec_proof_k_ge_one_counterexample`](Papers/arxiv_2308_02232/AlternatingChain.lean) proves for every $q > 1$
     that $\mu(i) = b_i(q^2)$ satisfies both displayed conditions of line 1114 with $\mu(0) = 1 \neq 0$,
     while [`alt_key_lemma_seq`](Papers/arxiv_2308_02232/AlternatingChain.lean) and
     [`altEven_key_lemma_seq`](Papers/arxiv_2308_02232/AlternatingChain.lean) prove the repaired $k \ge 0$ uniqueness
     statements.

6. **Section 4.4, Corollary `cor:alt_converg` for $Q_{\alt}$ (`Error_term.tex`, lines 1125, 1177, and 1182)**
   - **Source statement**: In the second display of Corollary `cor:alt_converg` (line 1125) and
     in its proof (lines 1177 and 1182), the modified total variation norm of
     $\nu' := \pi'_{\alt} - \frac{1}{q+1}(\pi'_{\alt} \circ q^2)$ is written as
     $\|\nu'\|_{tv} = \frac{\alpha(q) q}{q+1}$, yielding leading term
     $\frac{\alpha(q) q}{(q-1)(q+1)} q^{-2n}$ for $\|\delta_0 Q_{\alt}^n - \pi'_{\alt}\|_{tv}$.
   - **Note**: Since $\nu' \perp \mathbf{1}$ (so $\sum_{i \ge 0} \nu'(i) = 0$),
     $\nu'(0) = \frac{\alpha(q) q}{q+1} > 0$, and $\nu'(i) \le 0$ for all $i \ge 1$, the modified
     total variation norm (which omits the factor $1/2$, line 380) is
     $\|\nu'\|_{tv} = 2\nu'(0) = \frac{2\alpha(q) q}{q+1}$, giving the leading coefficient
     $\frac{2\alpha(q) q}{(q-1)(q+1)}$.
   - **Formal counterexample and repair**:
     [`cor_alt_even_missing_two_counterexample`](Papers/arxiv_2308_02232/AlternatingChain.lean) proves over $\mathbb{F}_2$
     ($q = 2$) that $\|\nu'\|_{tv} \neq \alpha(2) \cdot 2 / 3$ and that at $n = 3$ ($6 \times 6$
     alternating matrices over $\mathbb{F}_2$) the un-doubled leading term violates the stated
     $(\alpha(2)^{-2} - 1)^{1/2} \cdot 2^{-12}$ remainder bound. The amended formulas with the
     factor $2$ are formalized in [`tvNorm_altEvenLeadVec`](Papers/arxiv_2308_02232/AlternatingChain.lean),
     [`tvNorm_proj_delta_zero_altEven`](Papers/arxiv_2308_02232/AlternatingChain.lean),
     [`alt_even_tv_convergence_lt`](Papers/arxiv_2308_02232/AlternatingChain.lean), and
     [`cor_alt_even_full_converg`](Papers/arxiv_2308_02232/AlternatingChain.lean).

## Source & Attribution

- **Title**: *Error term in the Cohen-Lenstra heuristic via random matrix approach*
- **Author(s)**: Yue Xu, Xiuwu Zhu
- **Copyright**: Copyright © 2025 Yue Xu, Xiuwu Zhu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2308.02232 (`arXiv:2308.02232v2`); arXiv math.PR (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All Lean 4 theorems across the 15 modules in [`Papers/arxiv_2308_02232/`](Papers/arxiv_2308_02232/) are proved completely without `sorry` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Every declaration lives in `namespace Papers.arxiv_2308_02232`.

The formalization covers all mathematical definitions, lemmas, propositions, theorems, and corollaries in `Error_term.tex` (Sections 1.2–4.5), including quantitative $p$-adic cokernel asymptotics, reversible Markov spectral theory, Hilbert–Schmidt Markov chains, uniform and skew-centrosymmetric finite-field matrix coranks, and the symmetric, alternating, and Hermitian chains. Several minor source statement and proof discrepancies discovered during formalization are documented with formal counterexamples and verified repairs in `## Formalization Notes`.

**Non-theorem / open prose boundaries**:
- Sections 1.1–1.2 background survey prose on number field discriminants and class group statistics, open Questions 1–2 (`Error_term.tex` lines 146–158), the conjectural heuristic $E_{\pm,p}(G, X) \sim B_{\pm,p}(G) X^{\theta_{\pm,p}(G)}$ (lines 273–277), and Figure 1 (empirical plots of $\log|E_{-,p}(G,X)|/\log X$) are heuristic/open commentary and numerical plots rather than proved theorems, and are not asserted as theorems.
- Remark `rmk:truncation` (numerical matrix truncation reference) is non-theorem commentary; Remark `rmk:conterexample` (2) (sharpness for $m < -1$) is formalized as `key_lemma_counterexample_lt_neg_one`.

## Module Overview

| Module | Contents |
|:--- |:--- |
| [`WeightedL2.lean`](Papers/arxiv_2308_02232/WeightedL2.lean) | Weighted Hilbert spaces `WeightedL2` ($\ell^2(\pi)$) and `WeightedL2Old` ($\ell^2_{\mathrm{old}}(\pi)$), unitary equivalence `phiEquiv`, modified TV norm `tvNorm`, Cauchy–Schwarz inequality `tvNorm_le_norm`, canonical vectors (`delta`, `piVec`, `piScale`), general aperiodicity (`IsAperiodic`), and self-adjoint reversible Markov operators `markovOp` (Section 1.3, 2.1) |
| [`WeightedLpOld.lean`](Papers/arxiv_2308_02232/WeightedLpOld.lean) | General $\ell^p_{\mathrm{old}}(\pi)$ spaces (`WeightedLpOld`, $1 \le p \le \infty$), contraction bounds `norm_markovOpOld_le_one`, and $p=2$ intertwining `markovOpOld_two_intertwine` (Section 2.1) |
| [`QSeriesHelpers.lean`](Papers/arxiv_2308_02232/QSeriesHelpers.lean) | $q$-Euler products (`etaFin`, `etaInf`, `thetaM`, `alphaQ`, `betaQ`), stationary distributions (`piUniform`, `piSym`, `piAlt`, `piAltEven`, `piHer`) with `HasSum ... 1`, and Euler coefficients (`eulerB`, `eulerBAlt`) |
| [`FiniteFieldCorank.lean`](Papers/arxiv_2308_02232/FiniteFieldCorank.lean) | Uniform finite-field matrix corank distribution `corankProb`, Markov kernel `transUniform`, Gerth's identity `gerth_uniform_corank`, and odd-characteristic skew centrosymmetric reduction (`prob_corank_skewCentrosym_{even,odd}`) (Sections 1.3, 4.1, 4.2) |
| [`SpecialCorank.lean`](Papers/arxiv_2308_02232/SpecialCorank.lean) | Transition kernels (`transSym`, `transAlt`, `transAltEven`, `transHer`) and Gerth's Markov chain corank identities (`gerth_sym_corank`, `gerth_alt_{odd,even}_corank`, `gerth_her_corank`, `gerth_her_corank_of_quadExt`) across all characteristics (Sections 1.3, 4.3–4.5) |
| [`SpectralMarkov.lean`](Papers/arxiv_2308_02232/SpectralMarkov.lean) | Spectrum partition (`opSpectrum`, `pointSpectrum`, `continuousSpectrum`, `residualSpectrum`), Spectral Theorem parts (1)–(8), Hilbert–Schmidt operators, general aperiodicity (`not_hasEigenvalue_neg_one`), `thm:main_thm_spec` convergence bounds, and counterexamples for part (5) at $\lambda=0$ and strict `< ‖μ‖_π` (Sections 2.2, 3) |
| [`UniformChain.lean`](Papers/arxiv_2308_02232/UniformChain.lean) | Eigenbasis `uniformEigenbasis`, compactness, Hilbert–Schmidt norm, complete point spectrum `main_thm_uniform`, `key_lemma_seq`, `key_lemma_powerSeries`, and $m < -1$ counterexample `key_lemma_counterexample_lt_neg_one` (Sections 1.3, 3) |
| [`UniformAsymptotics.lean`](Papers/arxiv_2308_02232/UniformAsymptotics.lean) | Uniform $q$-power moments, `uniformLeadVec`, `cor_uniform_le`, `cor_uniform`, proof-norm counterexample `cor_uniform_norm_sq_erratum_counterexample`, Fulman–Goldstein comparison `compare_to_FG15`, and skew centrosymmetric asymptotics (Sections 1.3, 4.1, 4.2) |
| [`SymmetricChain.lean`](Papers/arxiv_2308_02232/SymmetricChain.lean) | Symmetric transition operator `symOp`, eigenbasis `symEigenbasis`, `thm_sym_spec`, and lines 994–996 proof-step counterexample `sym_spec_proof_even_part_erratum_counterexample` (Section 4.3) |
| [`SymmetricConvergence.lean`](Papers/arxiv_2308_02232/SymmetricConvergence.lean) | Symmetric moments `symMoment`, leading eigenvectors `symLeadVecPos`/`symLeadVecNeg`, parity-dependent asymptotic `cor_sym_converg`, and `explain_FG15_parity_split` (Section 4.3) |
| [`AlternatingChain.lean`](Papers/arxiv_2308_02232/AlternatingChain.lean) | Alternating chains `altOp` ($P_{\alt}$) and `altEvenOp` ($Q_{\alt}$), `thm_alt_spec`, `cor_alt_{odd,even}_converg`, and Section 4.4 counterexamples (`cor_alt_even_missing_two_counterexample`, `alt_spec_proof_k_ge_one_counterexample`) (Section 4.4) |
| [`HermitianChain.lean`](Papers/arxiv_2308_02232/HermitianChain.lean) | Hermitian chain `herOp` ($P_{\her}$), `herEigenbasis`, `thm_her_spec`, and `cor_her_converg` / `cor_her_converg_of_quadExt` (Section 4.5) |
| [`SpecialChainsOverview.lean`](Papers/arxiv_2308_02232/SpecialChainsOverview.lean) | Combined Section 1.3 spectral theorem `thm_special_chains_spectra` and finite-field instantiation for `P_sym`, `P_alt`, `Q_alt`, `P_her` (Section 1.3) |
| [`PadicFiberMeasure.lean`](Papers/arxiv_2308_02232/PadicFiberMeasure.lean) | $p$-adic matrix cokernels `padicCoker`, normalized Haar measure `haarMatrixMeasure`, mod-$p$ reduction, and exact fiber measure `measureReal_padicColModule_eq` via Smith normal form (Sections 1.2, 4.1) |
| [`PadicCokernel.lean`](Papers/arxiv_2308_02232/PadicCokernel.lean) | Submodule counting `natCard_padicSubmodule_quotientEquiv`, `uniformWeight`, `uniformSecondaryCoeff`, and quantitative $p$-adic cokernel theorem `main_thm0` / `main_thm0_isBigO` with $ZMod 2$ benchmarks (Sections 1.2, 4.1) |

## Main Source-to-Lean Mapping

| Source item (`Error_term.tex`) | Primary Lean declaration(s) | Notes |
|:--- |:--- |:--- |
| Theorem `thm:main_thm0` (L230–241) | `main_thm0`, `main_thm0_le`, `main_thm0_lt`, `main_thm0_isBigO` | Also proves sharper $(\eta_m/\eta_\infty - 1)^{1/2}$ constant |
| Theorem `thm:main_thm_uniform` (L327–329) | `main_thm_uniform`, `uniformEigenbasis` | Valid for all real $q > 1$, $m > -1$ |
| Corollary `cor:uniform` (L335–341) | `cor_uniform`, `cor_uniform_le`, `uniform_tv_convergence` | See `## Formalization Notes` item 3 on proof line 807 |
| Section 1.3 Theorem (L347–354) | `thm_special_chains_spectra`, `thm_special_chains_spectra_finiteField` | Bundles `P_sym`, `P_alt`, `Q_alt`, `P_her` |
| Section 2.1 Spaces & Operators (L384–432) | `WeightedL2`, `WeightedLpOld`, `phiEquiv`, `tvNorm_le_norm`, `markovOp`, `markovOpOld`, `norm_markovOpOld_le_one`, `markovOpOld_two_intertwine` | Full $1 \le p \le \infty$ contraction and $p=2$ intertwining |
| Section 2.2 Spectrum & Spectral Theorem (L441–482) | `opSpectrum_eq_union`, `residualSpectrum_eq_empty`, `finiteDimensional_eigenspace_ne_zero`, `exists_hilbertBasis_eigenvectors`, `spectralTheorem_part5_zero_counterexample` | Item (5) corrected to $\mu \neq 0$ (`## Formalization Notes` item 1) |
| Theorem `thm:main_thm_spec` (L487–500) | `norm_pow_sub_sum_proj_le`, `tvNorm_pow_sub_sum_proj_le`, `abs_tvNorm_pow_sub_pi_sub_proj_le`, `abs_tvNorm_pow_sub_pi_sub_pair_proj_le`, `not_hasEigenvalue_neg_one`, `main_thm_spec_strict_bound_counterexample` | Uses general `IsAperiodic`; non-strict constant (`## Formalization Notes` item 2) |
| Section 3 HS Definition (L560–562) | `IsHilbertSchmidtOp`, `isCompactOperator_of_isHilbertSchmidt`, `IsHilbertSchmidtMarkov` | Uses general `IsIrreducible` and `IsAperiodic`; trace-norm square formula |
| Lemma `lem:key_lemma` & Remark `rmk:conterexample` (2) (L704–731) | `key_lemma_seq`, `key_lemma_powerSeries`, `key_lemma_counterexample_lt_neg_one` | Real $m > -1$ vs $m < -1$ sharpness |
| Remark `rmk:comparetoFG15` (L812–826) | `compare_to_FG15` | Uniform bounds $1/(4q^{m+1}) < \text{lead} < 6/q^{m+1}$ |
| Section 4.2 Skew Centrosymmetric (L915–930) | `even_rank_of_isSkewCentrosymmetric`, `prob_corank_skewCentrosym_{even,odd}`, `skewCentrosym_{even,odd}_full_tv_asymptotic` | Odd characteristic $(2 : F) \neq 0$ |
| Theorem `thm:sym_spec` (L960–965) | `thm_sym_spec`, `sym_spec_proof_even_part_erratum_counterexample` | Proof line 994–996 discrepancy (`## Formalization Notes` item 4) |
| Corollary `cor:sym_converg` & Remark `rmk:explainFG15` (L1011–1061) | `cor_sym_converg`, `sym_tv_convergence_{le,lt}`, `explain_FG15_parity_split` | Parity split for $q > 2$ and equality at $q = 2$ |
| Section 4.4 Alternating Theorem & `cor:alt_converg` (L1103–1128) | `thm_alt_spec`, `cor_alt_odd_full_converg`, `cor_alt_even_full_converg`, `alt_spec_proof_k_ge_one_counterexample`, `cor_alt_even_missing_two_counterexample` | Factor $2$ repair for $Q_{\alt}$ (`## Formalization Notes` items 5–6) |
| Section 4.5 Hermitian Theorem & `cor:her_converg` (L1214–1258) | `thm_her_spec`, `cor_her_converg`, `cor_her_converg_of_quadExt` | Works in both abstract $\sigma$-Hermitian and $E = F(\theta)$ models |
